import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3:
-- odd primitive abundant n < 10^21 with 9 distinct prime factors, 3,5,7 | n, 2 <= v3 < 22, v3 != 3 mod 4
-- is pseudoperfect.
-- Credit: @bdolan02
-- Erdős Problem #470 (odd_weird_10_pow_21); Fang (2022), arXiv:2207.12906;
-- defining reduction R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1 by @AndrewRegnier
--   (blob 54daee05c4fd0565f0569469b712fc2552a455fb, canonical main 4d2659e03f9deacb81d3a654dd406a95983f3314).

/-!
# Odd Primitive Abundant Numbers with `3^2 · 5 · 7 ∣ n` and `ω(n) = 9` (`odd_weird_10_pow_21`)

Proves `OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1.H3`:

1. **Elementary proper-divisor cuts:** Proper abundant divisors `945 = 3^3·5·7`, `1575 = 3^2·5^2·7`,
   and `2205 = 3^2·5·7^2` force `v_3(n) = 2`, `v_5(n) = 1`, `v_7(n) = 1`, so
   `n = 315 · q₁^{a₁} · ... · q₆^{a₆}` (`q₁ < ... < q₆` primes), and deficiency of `315 · q₁`
   forces `q₁ ≥ 107`. Moreover `16 ∣ 624 ∣ σ(n)` and `3 ∣ σ(n), 2n` imply `δ := σ(n) - 2n ≡ 6 (mod 12)`.
2. **Dynamic `Ratio6Divs` pseudoperfectness theorem:** For `d = 315 · q₁^{a₁} · ... · q₅^{a₅}`,
   `d / 3` satisfies `Ratio6Divs (d / 3)` whenever `q₁ ≤ 613`. Combined with subset-sum coverage
   `Covers d.properDivisors L (Usum d - L)`, any non-pseudoperfect `n` satisfies `δ < L`.
3. **Pure algebraic closure for `107 ≤ q₁ ≤ 307` (`L = 3`):** Zero search. Five overlapping
   intervals of `315.divisors` cover `(315 · q₁).properDivisors` on `[3, U - 3]` for `q₁ ≤ 304`;
   `q₁ = 307` (`a₁ ∈ {1, 2}`) is certified via a 12-element bitmask + `checkSteps`; extending by
   `q₂..q₅` forces `δ < 3`, contradicting `δ ≥ 6`.
4. **Pure abundancy cutoff for `q₁ ≥ 617`:** Zero search. Six primes `≥ 617` force `σ(n)/n < 2`.
5. **Residual range `311 ≤ q₁ ≤ 613` (`L = 11500`):** A pigeonhole residue lemma over `{0, 1, 11}`
   (and `{0, 1}` away from `|q₂ mod q₁| ≤ 10`) proves `Covers d.properDivisors 11500 (Usum d - 11500)`
   and narrows any non-pseudoperfect excess to `δ ∈ [630, hi(q₁, q₂))` with `δ ≡ 6 (mod 12)` not
   representable in `S₀(q₁, q₂)`. A certified bitmask-free branch-and-bound verifier over the 346
   primes in `[311, 2803]` closes every remaining branch.
-/

namespace Erdos470OddWeird315H3

open ArithmeticFunction

private abbrev M_CAP : ℕ := 10 ^ 21 - 1
private abbrev M_CAP_M : ℕ := (10 ^ 21 - 1) / 315

/- ### Part 1: Geometric Sums, `sigma 1`, and Basic Divisor Identities -/

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | a + 1 => geomSum p a * p + 1

private lemma geomSum_eq_sum (p : ℕ) :
    ∀ a, geomSum p a = ∑ i ∈ Finset.range (a + 1), p ^ i
  | 0 => by simp [geomSum]
  | a + 1 => by
    rw [geomSum, geomSum_eq_sum p a, Finset.sum_mul]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [pow_zero, pow_succ]

private lemma sigma_prime_pow_eq_geomSum {p : ℕ} (hp : p.Prime) (a : ℕ) :
    sigma 1 (p ^ a) = geomSum p a := by
  rw [sigma_one_apply_prime_pow hp, geomSum_eq_sum]

private lemma geomSum_mul_sub (p : ℕ) (hp : 1 ≤ p) :
    ∀ a, geomSum p a * (p - 1) = p ^ (a + 1) - 1
  | 0 => by simp [geomSum]
  | a + 1 => by
    have ih := geomSum_mul_sub p hp a
    have hpow : 1 ≤ p ^ (a + 1) := Nat.one_le_pow _ _ (by omega)
    rw [geomSum, add_mul, one_mul, mul_assoc, mul_comm p (p - 1), ← mul_assoc, ih]
    have h1 : (p ^ (a + 1) - 1) * p = p ^ (a + 1 + 1) - p := by
      rw [Nat.sub_mul, one_mul, ← pow_succ]
    rw [h1]
    have h2 : p ≤ p ^ (a + 1 + 1) := by
      have : p ^ 1 ≤ p ^ (a + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      simpa using this
    omega

private lemma geomSum_pos (p a : ℕ) : 0 < geomSum p a := by
  cases a <;> simp [geomSum]

private lemma geomSum_lt_bound {p q a : ℕ} (hp : 2 ≤ p) (hpq : p ≤ q) :
    geomSum q a * (p - 1) < q ^ a * p := by
  have hmul := geomSum_mul_sub q (by omega) a
  have hlt1 : geomSum q a * (q - 1) < q ^ a * q := by
    rw [hmul, pow_succ]
    have hpos : 0 < q ^ a * q := Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    omega
  have hcross : q * (p - 1) ≤ p * (q - 1) := by
    have h1 : q * (p - 1) + q = q * p := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have h2 : p * (q - 1) + p = p * q := by
      rw [← Nat.mul_add_one, Nat.sub_add_cancel (by omega)]
    have h3 : q * p = p * q := mul_comm q p
    omega
  have hstep1 : geomSum q a * (p - 1) * q ≤ geomSum q a * (q - 1) * p := by
    calc
      geomSum q a * (p - 1) * q = geomSum q a * (q * (p - 1)) := by ring
      _ ≤ geomSum q a * (p * (q - 1)) := Nat.mul_le_mul_left _ hcross
      _ = geomSum q a * (q - 1) * p := by ring
  have hstep2 : geomSum q a * (q - 1) * p < q ^ a * p * q := by
    have := Nat.mul_lt_mul_of_pos_right hlt1 (show 0 < p by omega)
    simpa [mul_assoc, mul_comm, mul_left_comm] using this
  exact Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt hstep1 hstep2)

private lemma sigma_mul_of_coprime {a b : ℕ} (h : a.Coprime b) :
    sigma 1 (a * b) = sigma 1 a * sigma 1 b :=
  isMultiplicative_sigma.map_mul_of_coprime h

private def Usum (n : ℕ) : ℕ := ∑ i ∈ n.properDivisors, i

private lemma Usum_add_self {n : ℕ} (_hn : 0 < n) : Usum n + n = sigma 1 n := by
  rw [Usum, ← Nat.sum_divisors_eq_sum_properDivisors_add_self, sigma_one_apply]

private lemma abundant_iff_two_mul_lt_sigma {n : ℕ} (hn : 0 < n) :
    n.Abundant ↔ 2 * n < sigma 1 n := by
  rw [Nat.Abundant]
  have h := Usum_add_self hn
  rw [Usum] at h
  omega

private lemma deficient_iff_sigma_lt_two_mul {n : ℕ} (hn : 0 < n) :
    n.Deficient ↔ sigma 1 n < 2 * n := by
  rw [Nat.Deficient]
  have h := Usum_add_self hn
  rw [Usum] at h
  omega

private lemma sigma_mul_prime_pow_decomp {d p a : ℕ} (hp : p.Prime)
    (hndvd : ¬ p ∣ d) (ha : 1 ≤ a) :
    sigma 1 (d * p ^ a) = sigma 1 d + p * sigma 1 (d * p ^ (a - 1)) := by
  have hcop1 : d.Coprime (p ^ a) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right a
  have hcop2 : d.Coprime (p ^ (a - 1)) := (hp.coprime_iff_not_dvd.mpr hndvd).symm.pow_right (a - 1)
  rw [sigma_mul_of_coprime hcop1, sigma_mul_of_coprime hcop2,
      sigma_prime_pow_eq_geomSum hp a, sigma_prime_pow_eq_geomSum hp (a - 1)]
  cases a with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, geomSum]
    ring

private lemma sigma_ratio_mono {m d : ℕ} (hd : 0 < d) (hmd : m ∣ d) :
    sigma 1 m * d ≤ sigma 1 d * m := by
  rcases hmd with ⟨k, rfl⟩
  have hk : 0 < k := Nat.pos_of_mul_pos_left hd
  have hsub : m.divisors.image (· * k) ⊆ (m * k).divisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Nat.mem_divisors] at hx ⊢
    exact ⟨mul_dvd_mul_right hx.1 k, Nat.ne_of_gt hd⟩
  have hsum : sigma 1 m * k ≤ sigma 1 (m * k) := by
    rw [sigma_one_apply, sigma_one_apply, Finset.sum_mul]
    calc
      ∑ x ∈ m.divisors, x * k = ∑ y ∈ m.divisors.image (· * k), y := by
        rw [Finset.sum_image]
        intro x₁ _ x₂ _ h
        exact Nat.eq_of_mul_eq_mul_right hk h
      _ ≤ ∑ y ∈ (m * k).divisors, y := Finset.sum_le_sum_of_subset hsub
  calc
    sigma 1 m * (m * k) = sigma 1 m * k * m := by ring
    _ ≤ sigma 1 (m * k) * m := Nat.mul_le_mul_right m hsum

private lemma sigma_mul_prime_le {d q : ℕ} (hd : 0 < d) (hq : q.Prime) :
    sigma 1 (d * q) ≤ (q + 1) * sigma 1 d := by
  by_cases hdiv : q ∣ d
  · have hsub : (d * q).divisors ⊆ d.divisors ∪ d.divisors.image (q * ·) := by
      intro x hx
      rw [Nat.mem_divisors] at hx
      by_cases hxq : q ∣ x
      · rcases hxq with ⟨y, rfl⟩
        apply Finset.mem_union_right
        apply Finset.mem_image.mpr
        refine ⟨y, Nat.mem_divisors.mpr ⟨?_, Nat.ne_of_gt hd⟩, rfl⟩
        have h1 : q * y ∣ q * d := by simpa [mul_comm] using hx.1
        exact (mul_dvd_mul_iff_left hq.ne_zero).mp h1
      · apply Finset.mem_union_left
        rw [Nat.mem_divisors]
        refine ⟨?_, Nat.ne_of_gt hd⟩
        have hcop : x.Coprime q := (hq.coprime_iff_not_dvd.mpr hxq).symm
        exact hcop.dvd_of_dvd_mul_right hx.1
    rw [sigma_one_apply, sigma_one_apply]
    have hunion : ∑ x ∈ d.divisors ∪ d.divisors.image (q * ·), x ≤
        (∑ x ∈ d.divisors, x) + ∑ x ∈ d.divisors.image (q * ·), x := by
      have := Finset.sum_union_inter (s₁ := d.divisors) (s₂ := d.divisors.image (q * ·)) (f := fun x => x)
      omega
    calc
      ∑ x ∈ (d * q).divisors, x
          ≤ ∑ x ∈ d.divisors ∪ d.divisors.image (q * ·), x := Finset.sum_le_sum_of_subset hsub
      _ ≤ (∑ x ∈ d.divisors, x) + ∑ x ∈ d.divisors.image (q * ·), x := hunion
      _ = (∑ x ∈ d.divisors, x) + q * ∑ x ∈ d.divisors, x := by
        rw [Finset.sum_image, ← Finset.mul_sum]
        intro x₁ _ x₂ _ h
        exact Nat.eq_of_mul_eq_mul_left hq.pos h
      _ = (q + 1) * ∑ x ∈ d.divisors, x := by ring
  · have hcop : d.Coprime q := (hq.coprime_iff_not_dvd.mpr hdiv).symm
    have hsq : sigma 1 q = q + 1 := by
      simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq 1
    rw [sigma_mul_of_coprime hcop, hsq]
    linarith

private lemma Usum_mono_dvd {m d : ℕ} (hd : 0 < d) (hmd : m ∣ d) : Usum m ≤ Usum d := by
  by_cases heq : m = d
  · subst heq; exact le_rfl
  · have hsub : m.properDivisors ⊆ d.properDivisors := by
      intro x hx
      rw [Nat.mem_properDivisors] at hx ⊢
      exact ⟨dvd_trans hx.1 hmd, lt_of_lt_of_le hx.2 (Nat.le_of_dvd hd hmd)⟩
    exact Finset.sum_le_sum_of_subset hsub

private lemma pow_ge_base {q a : ℕ} (ha : 1 ≤ a) : q ≤ q ^ a := by
  by_cases hq : q = 0
  · subst hq; exact Nat.zero_le _
  · calc q = q ^ 1 := (pow_one q).symm
      _ ≤ q ^ a := Nat.pow_le_pow_right (by omega) ha

private lemma sigma_315 : sigma 1 315 = 624 := by
  have h1 : (315 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 1 := by norm_num
  rw [h1, sigma_mul_of_coprime (by decide), sigma_mul_of_coprime (by decide),
      sigma_prime_pow_eq_geomSum (by norm_num) 2,
      sigma_prime_pow_eq_geomSum (by norm_num) 1,
      sigma_prime_pow_eq_geomSum (by norm_num) 1]
  decide

private lemma sigma_945 : sigma 1 945 = 1920 := by
  have h1 : (945 : ℕ) = 3 ^ 3 * 5 ^ 1 * 7 ^ 1 := by norm_num
  rw [h1, sigma_mul_of_coprime (by decide), sigma_mul_of_coprime (by decide),
      sigma_prime_pow_eq_geomSum (by norm_num) 3,
      sigma_prime_pow_eq_geomSum (by norm_num) 1,
      sigma_prime_pow_eq_geomSum (by norm_num) 1]
  decide

private lemma sigma_1575 : sigma 1 1575 = 3224 := by
  have h1 : (1575 : ℕ) = 3 ^ 2 * 5 ^ 2 * 7 ^ 1 := by norm_num
  rw [h1, sigma_mul_of_coprime (by decide), sigma_mul_of_coprime (by decide),
      sigma_prime_pow_eq_geomSum (by norm_num) 2,
      sigma_prime_pow_eq_geomSum (by norm_num) 2,
      sigma_prime_pow_eq_geomSum (by norm_num) 1]
  decide

private lemma sigma_2205 : sigma 1 2205 = 4446 := by
  have h1 : (2205 : ℕ) = 3 ^ 2 * 5 ^ 1 * 7 ^ 2 := by norm_num
  rw [h1, sigma_mul_of_coprime (by decide), sigma_mul_of_coprime (by decide),
      sigma_prime_pow_eq_geomSum (by norm_num) 2,
      sigma_prime_pow_eq_geomSum (by norm_num) 1,
      sigma_prime_pow_eq_geomSum (by norm_num) 2]
  decide

private lemma Usum_315 : Usum 315 = 309 := by
  have h := Usum_add_self (show 0 < 315 by norm_num)
  rw [sigma_315] at h
  linarith

private lemma sigma_ge_208_105_of_315_dvd {d : ℕ} (hd : 0 < d) (h315 : 315 ∣ d) :
    208 * d ≤ 105 * sigma 1 d := by
  have hrat := sigma_ratio_mono hd h315
  rw [sigma_315] at hrat
  omega

private lemma Usum_ge_103_105_of_315_dvd {d : ℕ} (hd : 0 < d) (h315 : 315 ∣ d) :
    103 * d ≤ 105 * Usum d := by
  have h1 := sigma_ge_208_105_of_315_dvd hd h315
  have h2 := Usum_add_self hd
  omega

/- ### Part 2: Generic Subset-Sum Interval Coverage & Dynamic `Ratio6Divs` -/

private def Covers (S : Finset ℕ) (L R : ℕ) : Prop :=
  ∀ x, L ≤ x → x ≤ R → ∃ T ⊆ S, ∑ i ∈ T, i = x

private lemma covers_mono {S S' : Finset ℕ} {L R : ℕ} (hsub : S ⊆ S')
    (h : Covers S L R) : Covers S' L R := by
  intro x hL hR
  rcases h x hL hR with ⟨T, hTS, hsum⟩
  exact ⟨T, Finset.Subset.trans hTS hsub, hsum⟩

private lemma covers_of_complement {S : Finset ℕ} {L H : ℕ}
    (hCov : Covers S L H) (hHalf : ∑ i ∈ S, i ≤ 2 * H + 1) :
    Covers S L (∑ i ∈ S, i - L) := by
  intro x hL hR
  by_cases hx : x ≤ H
  · exact hCov x hL hx
  · let y := (∑ i ∈ S, i) - x
    have hyL : L ≤ y := by omega
    have hyH : y ≤ H := by omega
    rcases hCov y hyL hyH with ⟨T, hTS, hTsum⟩
    refine ⟨S \ T, Finset.sdiff_subset, ?_⟩
    have hsdiff := Finset.sum_sdiff (f := fun i => i) hTS
    omega

private lemma covers_insert_step {S : Finset ℕ} {e L : ℕ}
    (hCov : Covers S L (∑ i ∈ S, i - L)) (he : e ∉ S)
    (hL2 : 2 * L ≤ ∑ i ∈ S, i) (hstep : e + 2 * L ≤ ∑ i ∈ S, i + 1) :
    Covers (insert e S) L (∑ i ∈ insert e S, i - L) := by
  have hsum_ins : ∑ i ∈ insert e S, i = e + ∑ i ∈ S, i := Finset.sum_insert he
  rw [hsum_ins]
  intro x hL hR
  by_cases hx : x ≤ ∑ i ∈ S, i - L
  · rcases hCov x hL hx with ⟨T, hTS, hTsum⟩
    exact ⟨T, Finset.Subset.trans hTS (Finset.subset_insert e S), hTsum⟩
  · have hxeL : L ≤ x - e := by omega
    have hxeR : x - e ≤ ∑ i ∈ S, i - L := by omega
    rcases hCov (x - e) hxeL hxeR with ⟨T, hTS, hTsum⟩
    have heT : e ∉ T := fun h => he (hTS h)
    refine ⟨insert e T, Finset.insert_subset_insert e hTS, ?_⟩
    rw [Finset.sum_insert heT, hTsum]
    omega

private lemma covers_add_mul_disjoint {S₁ S₂ D : Finset ℕ} {q A B L R : ℕ}
    (hq : 0 < q) (h1 : S₁ ⊆ D) (h2 : S₂.image (q * ·) ⊆ D)
    (hdisj : Disjoint S₁ (S₂.image (q * ·)))
    (hC1 : Covers S₁ A B) (hgap : q ≤ B - A + 1) (hAB : A ≤ B)
    (hC2 : Covers S₂ L R) (hLR : L ≤ R) :
    Covers D (q * L + A) (q * R + B) := by
  intro x hlo hhi
  let k := min R ((x - A) / q)
  have hkL : L ≤ k := by
    apply le_min hLR
    exact (Nat.le_div_iff_mul_le hq).mpr (by rw [mul_comm]; omega)
  have hkR : k ≤ R := min_le_left _ _
  have hqk_le : q * k ≤ x - A := by
    have h1' : k ≤ (x - A) / q := min_le_right _ _
    have h2' := Nat.mul_le_mul_left q h1'
    exact le_trans h2' (Nat.mul_div_le (x - A) q)
  have hrA : A ≤ x - q * k := by omega
  have hrB : x - q * k ≤ B := by
    by_cases hcmp : (x - A) / q ≤ R
    · have hk_eq : k = (x - A) / q := min_eq_right hcmp
      rw [hk_eq]
      have hrem : x - A < q * ((x - A) / q) + q := by
        have := Nat.div_add_mod (x - A) q
        have hmod := Nat.mod_lt (x - A) hq
        omega
      omega
    · have hk_eq : k = R := min_eq_left (by omega)
      rw [hk_eq]
      omega
  rcases hC1 (x - q * k) hrA hrB with ⟨T₁, hT₁S, hT₁sum⟩
  rcases hC2 k hkL hkR with ⟨T₂, hT₂S, hT₂sum⟩
  have hT₂img : T₂.image (q * ·) ⊆ S₂.image (q * ·) := Finset.image_subset_image hT₂S
  have hdisjT : Disjoint T₁ (T₂.image (q * ·)) :=
    Disjoint.mono hT₁S hT₂img hdisj
  refine ⟨T₁ ∪ T₂.image (q * ·), Finset.union_subset (Finset.Subset.trans hT₁S h1)
    (Finset.Subset.trans hT₂img h2), ?_⟩
  rw [Finset.sum_union hdisjT, hT₁sum, Finset.sum_image, ← Finset.mul_sum, hT₂sum]
  · omega
  · intro a _ b _ h
    exact Nat.eq_of_mul_eq_mul_left hq h

private def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let m := subsetMask ds
    m ||| (m <<< d)

private lemma subsetMask_sound :
    ∀ (l : List ℕ), l.Nodup → ∀ x, (subsetMask l).testBit x = true →
      ∃ T ⊆ l.toFinset, ∑ i ∈ T, i = x
  | [], _, x, hx => by
    simp only [subsetMask] at hx
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k =>
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at hx
        have h2pow : 2 ≤ 2 ^ (k + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have hdiv0 : 1 / 2 ^ (k + 1) = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv0] at hx
        simp at hx
    subst hx0
    exact ⟨∅, Finset.empty_subset _, rfl⟩
  | d :: ds, hnd, x, hx => by
    rw [List.nodup_cons] at hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at hx
    rcases hx with h1 | h2
    · rcases subsetMask_sound ds hnd.2 x h1 with ⟨T, hTsub, hTsum⟩
      refine ⟨T, ?_, hTsum⟩
      intro y hy
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub hy)))
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [decide_eq_true_eq, Bool.and_eq_true] at h2
      rcases h2 with ⟨hge, hbit⟩
      rcases subsetMask_sound ds hnd.2 (x - d) hbit with ⟨T, hTsub, hTsum⟩
      have hdT : d ∉ T := fun hd => hnd.1 (List.mem_toFinset.mp (hTsub hd))
      refine ⟨insert d T, ?_, ?_⟩
      · intro y hy
        rw [Finset.mem_insert] at hy
        rcases hy with rfl | hyT
        · exact List.mem_toFinset.mpr (List.mem_cons_self ..)
        · exact List.mem_toFinset.mpr (List.mem_cons_of_mem d (List.mem_toFinset.mp (hTsub hyT)))
      · rw [Finset.sum_insert hdT, hTsum]
        omega

private def checkMaskRange (mask start : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => mask.testBit start && checkMaskRange mask (start + 1) len

private lemma checkMaskRange_sound (mask : ℕ) :
    ∀ len start, checkMaskRange mask start len = true →
      ∀ x, start ≤ x → x < start + len → mask.testBit x = true
  | 0, _, _, _, h1, h2 => by omega
  | len + 1, start, h, x, h1, h2 => by
    simp only [checkMaskRange, Bool.and_eq_true] at h
    by_cases hxeq : x = start
    · subst hxeq; exact h.1
    · exact checkMaskRange_sound mask len (start + 1) h.2 x (by omega) (by omega)

private lemma covers_of_checkMaskRange {l : List ℕ} {L R : ℕ}
    (hnd : l.Nodup) (hchk : checkMaskRange (subsetMask l) L (R - L + 1) = true) :
    Covers l.toFinset L R := by
  intro x hL hR
  have hbit := checkMaskRange_sound (subsetMask l) (R - L + 1) L hchk x hL (by omega)
  exact subsetMask_sound l hnd x hbit

private def checkSteps (L : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | e :: es, cur => (e + 2 * L ≤ cur + 1) && checkSteps L es (cur + e)

private lemma covers_append_steps (L : ℕ) :
    ∀ (rest : List ℕ) (S : Finset ℕ),
      rest.Nodup → (∀ e ∈ rest, e ∉ S) →
      2 * L ≤ ∑ i ∈ S, i →
      Covers S L (∑ i ∈ S, i - L) →
      checkSteps L rest (∑ i ∈ S, i) = true →
      Covers (S ∪ rest.toFinset) L (∑ i ∈ S ∪ rest.toFinset, i - L)
  | [], S, _, _, _, hCov, _ => by simpa using hCov
  | e :: es, S, hnd, hdisj, hL2, hCov, hchk => by
    rw [List.nodup_cons] at hnd
    simp only [checkSteps, Bool.and_eq_true, decide_eq_true_eq] at hchk
    have heS : e ∉ S := hdisj e (List.mem_cons_self ..)
    have hCov1 := covers_insert_step hCov heS hL2 hchk.1
    have hsum1 : ∑ i ∈ insert e S, i = e + ∑ i ∈ S, i := Finset.sum_insert heS
    have hdisj1 : ∀ y ∈ es, y ∉ insert e S := by
      intro y hy hyS
      rw [Finset.mem_insert] at hyS
      rcases hyS with rfl | hyS'
      · exact hnd.1 hy
      · exact hdisj y (List.mem_cons_of_mem e hy) hyS'
    have hchk' : checkSteps L es (∑ i ∈ insert e S, i) = true := by
      rw [hsum1, add_comm]
      exact hchk.2
    have hres := covers_append_steps L es (insert e S) hnd.2 hdisj1 (by omega) hCov1 hchk'
    have heq : insert e S ∪ es.toFinset = S ∪ (e :: es).toFinset := by
      ext y
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    simpa [heq] using hres

private lemma covers_mul_step_315 {L d q A B : ℕ} {S₁ : Finset ℕ}
    (hd : 0 < d) (h315 : 315 ∣ d) (h3L : 3 * L ≤ Usum d)
    (hq : q.Prime) (hq7 : 7 ≤ q)
    (hCov : Covers d.properDivisors L (Usum d - L))
    (hS1_sub : S₁ ⊆ (d * q).properDivisors)
    (hS1_ndvd : ∀ s ∈ S₁, ¬ q ∣ s)
    (hC1 : Covers S₁ A B) (hgap : q ≤ B - A + 1) (hAB : A ≤ B)
    (hoverlap : q * L + A ≤ Usum d - L + 1) :
    Covers (d * q).properDivisors L (Usum (d * q) - L) := by
  have hdq_pos : 0 < d * q := Nat.mul_pos hd hq.pos
  have h208 := sigma_ge_208_105_of_315_dvd hd h315
  have hUd_add : Usum d + d = sigma 1 d := Usum_add_self hd
  have hUdq_add : Usum (d * q) + d * q = sigma 1 (d * q) := Usum_add_self hdq_pos
  have hsig_le : sigma 1 (d * q) ≤ (q + 1) * sigma 1 d := sigma_mul_prime_le hd hq
  have h3U : 3 * Usum (d * q) ≤ (3 * q + 7) * Usum d := by
    have h3d : 3 * d ≤ 4 * Usum d := by omega
    have h3sig : 3 * sigma 1 d ≤ 7 * Usum d := by omega
    have h1 : Usum (d * q) ≤ q * Usum d + sigma 1 d := by nlinarith
    nlinarith
  have h2_sub : d.properDivisors.image (q * ·) ⊆ (d * q).properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Nat.mem_properDivisors] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [mul_comm d q]; exact mul_dvd_mul_left q hx.1
    · rw [mul_comm d q]; exact Nat.mul_lt_mul_of_pos_left hx.2 hq.pos
  have hdisj : Disjoint S₁ (d.properDivisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨x, _, rfl⟩
    exact hS1_ndvd (q * x) hs1 ⟨x, rfl⟩
  have hCov_hi : Covers (d * q).properDivisors (q * L + A) (q * (Usum d - L) + B) :=
    covers_add_mul_disjoint hq.pos hS1_sub h2_sub hdisj hC1 hgap hAB hCov (by omega)
  have hCov_lo : Covers (d * q).properDivisors L (Usum d - L) := by
    refine covers_mono ?_ hCov
    intro x hx
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨dvd_mul_of_dvd_left hx.1 q, lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_right d hq.pos)⟩
  have hCov_half : Covers (d * q).properDivisors L (q * (Usum d - L) + B) := by
    intro x hxL hxR
    by_cases hx : x ≤ Usum d - L
    · exact hCov_lo x hxL hx
    · exact hCov_hi x (by omega) hxR
  have hHalf : ∑ i ∈ (d * q).properDivisors, i ≤ 2 * (q * (Usum d - L) + B) + 1 := by
    change Usum (d * q) ≤ 2 * (q * (Usum d - L) + B) + 1
    have h6 : (3 * q + 7) * Usum d ≤ 6 * q * (Usum d - L) := by
      have hle_U : L ≤ Usum d := by omega
      have hmul_sub : q * (Usum d - L) + q * L = q * Usum d := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hle_U]
      nlinarith
    nlinarith
  exact covers_of_complement hCov_half hHalf

private lemma covers_mul_prime_pow_315 {L d q : ℕ} (a : ℕ)
    (hd : 0 < d) (h315 : 315 ∣ d) (h3L : 3 * L ≤ Usum d)
    (hq : q.Prime) (hq7 : 7 ≤ q)
    (hq_ov : (q + 2) * L ≤ Usum d + 1) (hq_gap : q + 2 * L ≤ Usum d + 1)
    (hndvd : ¬ q ∣ d) (hCov : Covers d.properDivisors L (Usum d - L)) :
    Covers (d * q ^ a).properDivisors L (Usum (d * q ^ a) - L) := by
  induction a with
  | zero => simpa using hCov
  | succ k ih =>
    rw [pow_succ, ← mul_assoc]
    have hdk_pos : 0 < d * q ^ k := Nat.mul_pos hd (Nat.pow_pos hq.pos)
    have h315k : 315 ∣ d * q ^ k := dvd_mul_of_dvd_left h315 _
    have hUdk_ge : Usum d ≤ Usum (d * q ^ k) := Usum_mono_dvd hdk_pos (dvd_mul_right d _)
    have hmul_ov : q * L + L ≤ Usum (d * q ^ k) - L + 1 := by
      have : (q + 2) * L = q * L + 2 * L := by ring
      omega
    refine covers_mul_step_315 hdk_pos h315k (by omega) hq hq7 ih ?_ ?_ hCov
      (by omega) (by omega) hmul_ov
    · intro x hx
      rw [Nat.mem_properDivisors] at hx ⊢
      refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx.1 _) q, ?_⟩
      have hle : d ≤ d * q ^ k * q := by
        have h1 : 1 ≤ q ^ k * q := Nat.mul_pos (Nat.pow_pos hq.pos) hq.pos
        nlinarith
      omega
    · intro x hx hqx
      rw [Nat.mem_properDivisors] at hx
      exact hndvd (dvd_trans hqx hx.1)

private lemma pseudoperfect_of_sum_eq_delta {n : ℕ} (hn : 0 < n) (hab : n.Abundant)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors) (hTsum : ∑ i ∈ T, i = sigma 1 n - 2 * n) :
    n.Pseudoperfect := by
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun i => i) hT
  have hU := Usum_add_self hn
  rw [Usum] at hU
  have h2n : 2 * n < sigma 1 n := (abundant_iff_two_mul_lt_sigma hn).mp hab
  omega

/- ### Part 3: Dynamic `Ratio6Divs` and `δ < L` Theorem -/

private def Ratio6Divs (d : ℕ) : Prop :=
  ∀ s A B, 0 < s → 6 * A ≤ B → s ≤ B → A ≤ s * d →
    ∃ c, c ∣ d ∧ A ≤ s * c ∧ s * c ≤ B

private lemma Ratio6Divs.mul {d q : ℕ} (hd : Ratio6Divs d) (hq1 : 1 ≤ q) (hq6 : q ≤ 6 * d) :
    Ratio6Divs (d * q) := by
  intro s A B hs h6 hB hA
  by_cases hle : A ≤ s * d
  · rcases hd s A B hs h6 hB hle with ⟨c, hcd, hcA, hcB⟩
    exact ⟨c, dvd_mul_of_dvd_left hcd q, hcA, hcB⟩
  · have hsq_pos : 0 < s * q := Nat.mul_pos hs (by omega)
    have hsq_le : s * q ≤ B := by
      have h1 : s * q ≤ s * (6 * d) := Nat.mul_le_mul_left s hq6
      have h2 : s * (6 * d) = 6 * (s * d) := by ring
      omega
    have hA' : A ≤ (s * q) * d := by
      calc A ≤ s * (d * q) := hA
        _ = (s * q) * d := by ring
    rcases hd (s * q) A B hsq_pos h6 hsq_le hA' with ⟨c, hcd, hcA, hcB⟩
    refine ⟨c * q, mul_dvd_mul_right hcd q, ?_, ?_⟩
    · calc A ≤ s * q * c := hcA
        _ = s * (c * q) := by ring
    · calc s * (c * q) = s * q * c := by ring
        _ ≤ B := hcB

private lemma Ratio6Divs.mul_pow {d q : ℕ} (hd : Ratio6Divs d) (hq1 : 1 ≤ q) (hq6 : q ≤ 6 * d) :
    ∀ a : ℕ, Ratio6Divs (d * q ^ a)
  | 0 => by simpa using hd
  | k + 1 => by
    rw [pow_succ, ← mul_assoc]
    have hih := hd.mul_pow hq1 hq6 k
    have hle : d ≤ d * q ^ k := Nat.le_mul_of_pos_right d (Nat.pow_pos (by omega))
    exact hih.mul hq1 (le_trans hq6 (Nat.mul_le_mul_left 6 hle))

private lemma Ratio6Divs_105 : Ratio6Divs 105 := by
  intro s A B _ h6 hB hA
  by_cases h1 : A ≤ s * 1
  · exact ⟨1, by norm_num, h1, by omega⟩
  by_cases h3 : A ≤ s * 3
  · exact ⟨3, by norm_num, h3, by omega⟩
  by_cases h5 : A ≤ s * 5
  · exact ⟨5, by norm_num, h5, by omega⟩
  by_cases h7 : A ≤ s * 7
  · exact ⟨7, by norm_num, h7, by omega⟩
  by_cases h15 : A ≤ s * 15
  · exact ⟨15, by norm_num, h15, by omega⟩
  by_cases h21 : A ≤ s * 21
  · exact ⟨21, by norm_num, h21, by omega⟩
  by_cases h35 : A ≤ s * 35
  · exact ⟨35, by norm_num, h35, by omega⟩
  · exact ⟨105, dvd_rfl, hA, by omega⟩

private lemma delta_lt_L_of_weird_ratio6 {L d p a : ℕ}
    (hd : 0 < d) (h315 : 315 ∣ d) (hL_d : 100 * L ≤ d)
    (hCov : Covers d.properDivisors L (Usum d - L))
    (hRat : Ratio6Divs (d / 3))
    (hp : p.Prime) (hp_lo : 4 ≤ p) (hp_hi : 2 * p ≤ d)
    (hndvd : ¬ p ∣ d) (ha : 1 ≤ a)
    (hab : (d * p ^ a).Abundant) (hnotpp : ¬ (d * p ^ a).Pseudoperfect)
    (hdef : ∀ x ∈ (d * p ^ a).properDivisors, x.Deficient) :
    sigma 1 (d * p ^ a) - 2 * (d * p ^ a) < L := by
  set n := d * p ^ a with hn_def
  have hn_pos : 0 < n := Nat.mul_pos hd (Nat.pow_pos hp.pos)
  set d' := d * p ^ (a - 1) with hd'_def
  have hd'_pos : 0 < d' := Nat.mul_pos hd (Nat.pow_pos hp.pos)
  have hn_eq_d' : n = d' * p := by
    rw [hn_def, hd'_def, mul_assoc, ← pow_succ]
    congr 2; omega
  have hd'_mem : d' ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p, hn_eq_d'⟩, ?_⟩
    rw [hn_eq_d']; have := hp.two_le; nlinarith
  have hd'_defic : sigma 1 d' < 2 * d' :=
    (deficient_iff_sigma_lt_two_mul hd'_pos).mp (hdef d' hd'_mem)
  have hsig_n : sigma 1 n = sigma 1 d + p * sigma 1 d' :=
    sigma_mul_prime_pow_decomp hp hndvd ha
  set δ := sigma 1 n - 2 * n with hδ_def
  have h2n_lt : 2 * n < sigma 1 n := (abundant_iff_two_mul_lt_sigma hn_pos).mp hab
  have hδ_hi_p : δ + p ≤ sigma 1 d := by
    have h1 : 2 * n = 2 * p * d' := by rw [hn_eq_d']; ring
    have h2 : p * (2 * d' - sigma 1 d') ≥ p := by
      have : 1 ≤ 2 * d' - sigma 1 d' := by omega
      nlinarith
    have h3 : p * sigma 1 d' + p * (2 * d' - sigma 1 d') = 2 * p * d' := by
      rw [← Nat.mul_add, Nat.add_sub_cancel' (le_of_lt hd'_defic)]; ring
    omega
  have h3_dvd : 3 ∣ d := dvd_trans (by norm_num : 3 ∣ 315) h315
  have h3_div : 3 * (d / 3) = d := Nat.mul_div_cancel' h3_dvd
  have hUd_add : Usum d + d = sigma 1 d := Usum_add_self hd
  have hU103 : 103 * d ≤ 105 * Usum d := Usum_ge_103_105_of_315_dvd hd h315
  have hd_mem_n : d ∈ n.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨p ^ a, rfl⟩, ?_⟩
    have hpa : 1 < p ^ a := by
      calc 1 < p := hp.one_lt
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ a := Nat.pow_le_pow_right hp.pos ha
    nlinarith
  have hd_pdivs_sub : d.properDivisors ⊆ n.properDivisors := by
    intro x hx
    rw [Nat.mem_properDivisors] at hx ⊢
    exact ⟨dvd_mul_of_dvd_left hx.1 _, lt_of_lt_of_le hx.2 (Nat.le_mul_of_pos_right d (Nat.pow_pos hp.pos))⟩
  have hpc_mem : ∀ c, c ∣ d / 3 → p * c ∈ n.properDivisors := by
    intro c hc
    have hcd3_le : c ≤ d / 3 := Nat.le_of_dvd (by omega) hc
    have hcd : c ∣ d := dvd_trans hc (Nat.div_dvd_of_dvd h3_dvd)
    have hpc_dvd : p * c ∣ n := by
      have h1 : p * c ∣ d * p := by
        rw [mul_comm d p]; exact mul_dvd_mul_left p hcd
      have h2 : d * p ∣ d * p ^ a :=
        mul_dvd_mul_left d (dvd_pow_self p (by omega))
      exact dvd_trans h1 h2
    have hpc_lt : p * c < n := by
      have h1 : p * c ≤ p * (d / 3) := Nat.mul_le_mul_left p hcd3_le
      have h2 : p * (d / 3) < p * d := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
      have h3 : p * d ≤ d * p ^ a := by
        rw [mul_comm p d]; exact Nat.mul_le_mul_left d (pow_ge_base ha)
      omega
    exact Nat.mem_properDivisors.mpr ⟨hpc_dvd, hpc_lt⟩
  by_contra hge
  push Not at hge
  by_cases hcase1 : δ ≤ Usum d - L
  · rcases hCov δ hge hcase1 with ⟨T, hT, hTsum⟩
    exact hnotpp (pseudoperfect_of_sum_eq_delta hn_pos hab
      (Finset.Subset.trans hT hd_pdivs_sub) hTsum)
  · by_cases hcase2 : d + L ≤ δ
    · by_cases hcase2a : δ - d ≤ Usum d - L
      · rcases hCov (δ - d) (by omega) hcase2a with ⟨T, hT, hTsum⟩
        have hdT : d ∉ T := fun h => (Nat.mem_properDivisors.mp (hT h)).2.ne rfl
        refine hnotpp (pseudoperfect_of_sum_eq_delta hn_pos hab
          (Finset.insert_subset hd_mem_n (Finset.Subset.trans hT hd_pdivs_sub)) ?_)
        rw [Finset.sum_insert hdT, hTsum]; omega
      · -- Case 4: d + L <= δ and Usum d - L < δ - d (so p < L)
        set A := (δ - d) - (Usum d - L)
        set B := (δ - d) - L
        have h6AB : 6 * A ≤ B := by omega
        have hpB : p ≤ B := by omega
        have hA_end : A ≤ p * (d / 3) := by
          have h4d : 4 * (d / 3) ≤ p * (d / 3) := Nat.mul_le_mul_right (d / 3) hp_lo
          omega
        rcases hRat p A B hp.pos h6AB hpB hA_end with ⟨c, hc_dvd, hcA, hcB⟩
        set x := p * c
        rcases hCov (δ - d - x) (by omega) (by omega) with ⟨T, hT, hTsum⟩
        have hx_not_T : x ∉ T := by
          intro hxT
          have hxd : x ∣ d := (Nat.mem_properDivisors.mp (hT hxT)).1
          exact hndvd (dvd_trans ⟨c, rfl⟩ hxd)
        have hd_not_T : d ∉ T := fun h => (Nat.mem_properDivisors.mp (hT h)).2.ne rfl
        have hd_ne_x : d ≠ x := fun h => hndvd (h ▸ ⟨c, rfl⟩)
        have hd_not_ins : d ∉ insert x T := by
          simp only [Finset.mem_insert, not_or]; exact ⟨hd_ne_x, hd_not_T⟩
        refine hnotpp (pseudoperfect_of_sum_eq_delta hn_pos hab
          (Finset.insert_subset hd_mem_n (Finset.insert_subset (hpc_mem c hc_dvd)
            (Finset.Subset.trans hT hd_pdivs_sub))) ?_)
        rw [Finset.sum_insert hd_not_ins, Finset.sum_insert hx_not_T, hTsum]
        omega
    · -- Case 2: Usum d - L < δ < d + L
      set A := δ - (Usum d - L)
      set B := δ - L
      have h6AB : 6 * A ≤ B := by omega
      have hpB : p ≤ B := by omega
      have hA_end : A ≤ p * (d / 3) := by
        have h4d : 4 * (d / 3) ≤ p * (d / 3) := Nat.mul_le_mul_right (d / 3) hp_lo
        omega
      rcases hRat p A B hp.pos h6AB hpB hA_end with ⟨c, hc_dvd, hcA, hcB⟩
      set x := p * c
      rcases hCov (δ - x) (by omega) (by omega) with ⟨T, hT, hTsum⟩
      have hx_not_T : x ∉ T := by
        intro hxT
        have hxd : x ∣ d := (Nat.mem_properDivisors.mp (hT hxT)).1
        exact hndvd (dvd_trans ⟨c, rfl⟩ hxd)
      refine hnotpp (pseudoperfect_of_sum_eq_delta hn_pos hab
        (Finset.insert_subset (hpc_mem c hc_dvd) (Finset.Subset.trans hT hd_pdivs_sub)) ?_)
      rw [Finset.sum_insert hx_not_T, hTsum]
      omega

/- ### Part 4: Divisors of `315` and Pure Algebraic Closure for `107 ≤ q₁ ≤ 307` -/

private def pdivs315List : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105]
private def divs315List : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 315]

private def in315 (x : ℕ) : Bool :=
  (x ≤ 624) && (x != 2) && (x != 307) && (x != 317) && (x != 622) && !(310 ≤ x && x ≤ 314)

private lemma pdivs315List_nodup : pdivs315List.Nodup := by decide
private lemma divs315List_nodup : divs315List.Nodup := by decide

private lemma pdivs315List_sub : pdivs315List.toFinset ⊆ (315 : ℕ).properDivisors := by
  intro x hx
  simp only [pdivs315List, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_properDivisors.mpr (by norm_num)

private lemma divs315List_sub : divs315List.toFinset ⊆ (315 : ℕ).divisors := by
  intro x hx
  simp only [divs315List, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact Nat.mem_divisors.mpr (by norm_num)

private def pdivs315Base : List ℕ := [1, 3, 5, 7]
private def pdivs315Rest : List ℕ := [9, 15, 21, 35, 45, 63, 105]

private lemma pdivs315Base_nodup : pdivs315Base.Nodup := by decide
private lemma pdivs315Base_sum : ∑ i ∈ pdivs315Base.toFinset, i = 16 := by decide
private lemma pdivs315Base_mask : checkMaskRange (subsetMask pdivs315Base) 3 11 = true := by decide
private lemma pdivs315Rest_nodup : pdivs315Rest.Nodup := by decide
private lemma pdivs315Rest_disj : ∀ e ∈ pdivs315Rest, e ∉ pdivs315Base.toFinset := by decide
private lemma pdivs315Rest_steps : checkSteps 3 pdivs315Rest 16 = true := by decide
private lemma pdivs315_union_eq : pdivs315Base.toFinset ∪ pdivs315Rest.toFinset = pdivs315List.toFinset := by decide
private lemma pdivs315List_sum : ∑ i ∈ pdivs315List.toFinset, i = 309 := by decide

private lemma covers_pdivs315List : Covers pdivs315List.toFinset 3 306 := by
  have hbase : Covers pdivs315Base.toFinset 3 (∑ i ∈ pdivs315Base.toFinset, i - 3) := by
    rw [pdivs315Base_sum]
    exact covers_of_checkMaskRange pdivs315Base_nodup pdivs315Base_mask
  have hcov := covers_append_steps 3 pdivs315Rest pdivs315Base.toFinset
    pdivs315Rest_nodup pdivs315Rest_disj (by rw [pdivs315Base_sum]; norm_num) hbase
    (by rw [pdivs315Base_sum]; exact pdivs315Rest_steps)
  rw [pdivs315_union_eq, pdivs315List_sum] at hcov
  exact hcov

private lemma covers_pdivs315 : Covers (315 : ℕ).properDivisors 3 306 :=
  covers_mono pdivs315List_sub covers_pdivs315List

private lemma covers_divs315_hi : Covers (315 : ℕ).divisors 318 621 := by
  intro x hlo hhi
  rcases covers_pdivs315 (x - 315) (by omega) (by omega) with ⟨T, hT, hsum⟩
  have h315T : 315 ∉ T := fun h => (Nat.mem_properDivisors.mp (hT h)).2.ne rfl
  have h315_mem : 315 ∈ (315 : ℕ).divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by norm_num⟩
  refine ⟨insert 315 T, Finset.insert_subset h315_mem
    (Finset.Subset.trans hT Nat.properDivisors_subset_divisors), ?_⟩
  rw [Finset.sum_insert h315T, hsum]; omega

private lemma in315_sound {x : ℕ} (hx : in315 x = true) :
    ∃ T ⊆ (315 : ℕ).divisors, ∑ i ∈ T, i = x := by
  have hspec : x ≤ 624 ∧ x ≠ 2 ∧ x ≠ 307 ∧ x ≠ 317 ∧ x ≠ 622 ∧ ¬(310 ≤ x ∧ x ≤ 314) := by
    simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at hx
    exact ⟨hx.1.1.1.1.1, hx.1.1.1.1.2, hx.1.1.1.2, hx.1.1.2, hx.1.2, by
      rcases hx.2 with h | h <;> omega⟩
  by_cases h1 : 3 ≤ x ∧ x ≤ 306
  · rcases covers_pdivs315 x h1.1 h1.2 with ⟨T, hT, hsum⟩
    exact ⟨T, Finset.Subset.trans hT Nat.properDivisors_subset_divisors, hsum⟩
  by_cases h2 : 318 ≤ x ∧ x ≤ 621
  · exact covers_divs315_hi x h2.1 h2.2
  have hcases : x = 0 ∨ x = 1 ∨ x = 308 ∨ x = 309 ∨ x = 315 ∨ x = 316 ∨ x = 623 ∨ x = 624 := by omega
  have h1_pdiv : 1 ∈ (315 : ℕ).properDivisors := Nat.mem_properDivisors.mpr (by norm_num)
  have h1_div : 1 ∈ (315 : ℕ).divisors := Nat.mem_divisors.mpr (by norm_num)
  have h315_div : 315 ∈ (315 : ℕ).divisors := Nat.mem_divisors.mpr (by norm_num)
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, Finset.singleton_subset_iff.mpr h1_div, by simp⟩
  · refine ⟨(315 : ℕ).properDivisors.erase 1,
      Finset.Subset.trans (Finset.erase_subset _ _) Nat.properDivisors_subset_divisors, ?_⟩
    have hsum := Finset.add_sum_erase (s := (315 : ℕ).properDivisors) (f := fun i => i) h1_pdiv
    change 1 + ∑ i ∈ (315 : ℕ).properDivisors.erase 1, i = Usum 315 at hsum
    rw [Usum_315] at hsum; omega
  · exact ⟨(315 : ℕ).properDivisors, Nat.properDivisors_subset_divisors, Usum_315⟩
  · exact ⟨{315}, Finset.singleton_subset_iff.mpr h315_div, by simp⟩
  · refine ⟨insert 1 {315}, Finset.insert_subset h1_div (Finset.singleton_subset_iff.mpr h315_div), ?_⟩
    simp
  · refine ⟨(315 : ℕ).divisors.erase 1, Finset.erase_subset _ _, ?_⟩
    have hsum := Finset.add_sum_erase (s := (315 : ℕ).divisors) (f := fun i => i) h1_div
    have hs315 : ∑ i ∈ (315 : ℕ).divisors, i = 624 := by rw [← sigma_one_apply]; exact sigma_315
    omega
  · exact ⟨(315 : ℕ).divisors, Finset.Subset.refl _, by rw [← sigma_one_apply]; exact sigma_315⟩

private lemma covers_315_mul_prime_le304 {q : ℕ} (hq : q.Prime) (hq_lo : 107 ≤ q) (hq_hi : q ≤ 304) :
    Covers (315 * q).properDivisors 3 (Usum (315 * q) - 3) := by
  have hndvd : ¬ q ∣ 315 := by
    intro h
    have hle := Nat.le_of_dvd (by norm_num) h
    have hcases : q ∣ 3 ∨ q ∣ 5 ∨ q ∣ 7 := by
      have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
      rw [h315] at h
      rcases hq.dvd_mul.mp h with h1 | h7
      · rcases hq.dvd_mul.mp h1 with h2 | h5
        · rcases hq.dvd_mul.mp h2 with h3 | h3 <;> exact Or.inl h3
        · exact Or.inr (Or.inl h5)
      · exact Or.inr (Or.inr h7)
    rcases hcases with h3 | h5 | h7
    · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hcop : (315 : ℕ).Coprime q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
  have h1_sub : (315 : ℕ).divisors ⊆ (315 * q).properDivisors := by
    intro x hx
    rw [Nat.mem_divisors] at hx
    rw [Nat.mem_properDivisors]
    refine ⟨dvd_mul_of_dvd_left hx.1 q, ?_⟩
    have hle := Nat.le_of_dvd (by norm_num) hx.1
    nlinarith
  have h1p_sub : (315 : ℕ).properDivisors ⊆ (315 * q).properDivisors :=
    Finset.Subset.trans Nat.properDivisors_subset_divisors h1_sub
  have h2_sub : (315 : ℕ).properDivisors.image (q * ·) ⊆ (315 * q).properDivisors := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    rw [Nat.mem_properDivisors] at hx ⊢
    refine ⟨?_, ?_⟩
    · rw [mul_comm 315 q]; exact mul_dvd_mul_left q hx.1
    · rw [mul_comm 315 q]; exact Nat.mul_lt_mul_of_pos_left hx.2 hq.pos
  have hdisj : Disjoint (315 : ℕ).divisors ((315 : ℕ).properDivisors.image (q * ·)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rcases Finset.mem_image.mp hs2 with ⟨x, _, rfl⟩
    exact hndvd (dvd_trans ⟨x, rfl⟩ (Nat.mem_divisors.mp hs1).1)
  have hq_mem : q ∈ (315 * q).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨315, mul_comm 315 q⟩, by nlinarith⟩
  have hq_not_315 : ∀ y ∈ (315 : ℕ).divisors, y ≠ q := by
    intro y hy heq
    subst heq
    exact hndvd (Nat.mem_divisors.mp hy).1
  -- Interval 1: [3, 306]
  have hI1 : Covers (315 * q).properDivisors 3 306 := covers_mono h1p_sub covers_pdivs315
  -- Interval 2: [q + 3, q + 306]
  have hI2 : Covers (315 * q).properDivisors (q + 3) (q + 306) := by
    intro x hlo hhi
    rcases covers_pdivs315 (x - q) (by omega) (by omega) with ⟨T, hT, hTsum⟩
    have hqT : q ∉ T := fun h => hq_not_315 q (Nat.properDivisors_subset_divisors (hT h)) rfl
    refine ⟨insert q T, Finset.insert_subset hq_mem (Finset.Subset.trans hT h1p_sub), ?_⟩
    rw [Finset.sum_insert hqT, hTsum]; omega
  -- Interval 3: [318, 621]
  have hI3 : Covers (315 * q).properDivisors 318 621 := covers_mono h1_sub covers_divs315_hi
  -- Interval 4: [q + 318, q + 621]
  have hI4 : Covers (315 * q).properDivisors (q + 318) (q + 621) := by
    intro x hlo hhi
    rcases covers_divs315_hi (x - q) (by omega) (by omega) with ⟨T, hT, hTsum⟩
    have hqT : q ∉ T := fun h => hq_not_315 q (hT h) rfl
    refine ⟨insert q T, Finset.insert_subset hq_mem (Finset.Subset.trans hT h1_sub), ?_⟩
    rw [Finset.sum_insert hqT, hTsum]; omega
  -- Interval 5: [3 * q + 3, 306 * q + 306]
  have hI5 : Covers (315 * q).properDivisors (3 * q + 3) (306 * q + 306) := by
    have hdisj' : Disjoint (315 : ℕ).properDivisors ((315 : ℕ).properDivisors.image (q * ·)) :=
      Disjoint.mono_left Nat.properDivisors_subset_divisors hdisj
    have h := covers_add_mul_disjoint hq.pos h1p_sub h2_sub hdisj'
      covers_pdivs315 (by omega) (by omega) covers_pdivs315 (by omega)
    simpa [mul_comm] using h
  -- Stitch all 5 intervals into [3, 306 * q + 306]
  have hHalfCov : Covers (315 * q).properDivisors 3 (306 * q + 306) := by
    intro x hlo hhi
    by_cases c1 : x ≤ 306
    · exact hI1 x hlo c1
    by_cases c2 : x ≤ q + 306
    · exact hI2 x (by omega) c2
    by_cases c3 : x ≤ 621
    · exact hI3 x (by omega) c3
    by_cases c4 : x ≤ q + 621
    · exact hI4 x (by omega) c4
    · exact hI5 x (by omega) hhi
  have hUsum : Usum (315 * q) = 309 * q + 624 := by
    have h1 := Usum_add_self (show 0 < 315 * q by positivity)
    have hsq : sigma 1 q = q + 1 := by
      simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq 1
    rw [sigma_mul_of_coprime hcop, sigma_315, hsq] at h1
    omega
  refine covers_of_complement hHalfCov ?_
  change Usum (315 * q) ≤ 2 * (306 * q + 306) + 1
  omega

private lemma covers_315_mul_prime_pow_le304 {q : ℕ} (a : ℕ) (hq : q.Prime)
    (hq_lo : 107 ≤ q) (hq_hi : q ≤ 304) (ha : 1 ≤ a) :
    Covers (315 * q ^ a).properDivisors 3 (Usum (315 * q ^ a) - 3) := by
  have hndvd : ¬ q ∣ 315 := by
    intro h
    have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315] at h
    rcases hq.dvd_mul.mp h with h1 | h7
    · rcases hq.dvd_mul.mp h1 with h2 | h5
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ha
  induction k with
  | zero => simpa using covers_315_mul_prime_le304 hq hq_lo hq_hi
  | succ m ih =>
    have hpow : 315 * q ^ (m + 1 + 1) = (315 * q ^ (m + 1)) * q := by
      rw [pow_succ, mul_assoc]
    rw [hpow]
    have hd_pos : 0 < 315 * q ^ (m + 1) := Nat.mul_pos (by norm_num) (Nat.pow_pos hq.pos)
    have h315d : 315 ∣ 315 * q ^ (m + 1) := dvd_mul_right 315 _
    have hUge : 33687 ≤ Usum (315 * q ^ (m + 1)) := by
      have h1 : Usum (315 * q) ≤ Usum (315 * q ^ (m + 1)) :=
        Usum_mono_dvd hd_pos (mul_dvd_mul_left 315 (dvd_pow_self q (by omega)))
      have hcop : (315 : ℕ).Coprime q := (hq.coprime_iff_not_dvd.mpr hndvd).symm
      have h2 := Usum_add_self (show 0 < 315 * q by positivity)
      have hsq : sigma 1 q = q + 1 := by
        simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq 1
      rw [sigma_mul_of_coprime hcop, sigma_315, hsq] at h2
      omega
    refine covers_mul_step_315 hd_pos h315d (by omega) hq (by omega) (ih (by omega)) ?_ ?_
      covers_pdivs315 (by omega) (by omega) (by omega)
    · intro x hx
      rw [Nat.mem_properDivisors] at hx ⊢
      refine ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hx.1 _) q, ?_⟩
      have hq1 : 1 ≤ q ^ (m + 1) * q := Nat.mul_pos (Nat.pow_pos hq.pos) hq.pos
      nlinarith
    · intro x hx hqx
      rw [Nat.mem_properDivisors] at hx
      exact hndvd (dvd_trans hqx hx.1)

private def pref307List : List ℕ := [1, 3, 5, 7, 9, 15, 21, 35, 45, 63, 105, 307]
private def rest307_1List : List ℕ := [315, 921, 1535, 2149, 2763, 4605, 6447, 10745, 13815, 19341, 32235]
private def rest307_2List : List ℕ := [315, 921, 1535, 2149, 2763, 4605, 6447, 10745, 13815, 19341, 32235, 94249, 96705, 282747, 471245, 659743, 848241, 1413735, 1979229, 3298715, 4241205, 5937687, 9896145]

private lemma pref307_eq_insert : pref307List.toFinset = insert 307 pdivs315List.toFinset := by decide
private lemma pref307_sum : ∑ i ∈ pref307List.toFinset, i = 616 := by
  rw [pref307_eq_insert, Finset.sum_insert (by decide : (307 : ℕ) ∉ pdivs315List.toFinset), pdivs315List_sum]

private lemma covers_pref307 : Covers pref307List.toFinset 3 (∑ i ∈ pref307List.toFinset, i - 3) := by
  rw [pref307_sum, pref307_eq_insert]
  have h307_not : (307 : ℕ) ∉ pdivs315List.toFinset := by decide
  have h1_in : (1 : ℕ) ∈ pdivs315List.toFinset := by decide
  intro x hlo hhi
  by_cases h1 : x ≤ 306
  · rcases covers_pdivs315List x hlo h1 with ⟨T, hT, hsum⟩
    exact ⟨T, Finset.Subset.trans hT (Finset.subset_insert 307 _), hsum⟩
  by_cases h2 : x = 307
  · subst h2
    exact ⟨{307}, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self 307 _), by simp⟩
  by_cases h3 : x = 308
  · subst h3
    refine ⟨insert 307 {1}, Finset.insert_subset (Finset.mem_insert_self 307 _)
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem h1_in)), ?_⟩
    simp
  by_cases h4 : x = 309
  · subst h4
    exact ⟨pdivs315List.toFinset, Finset.subset_insert 307 _, pdivs315List_sum⟩
  · rcases covers_pdivs315List (x - 307) (by omega) (by omega) with ⟨T, hT, hsum⟩
    have h307T : 307 ∉ T := fun h => h307_not (hT h)
    refine ⟨insert 307 T, Finset.insert_subset_insert 307 hT, ?_⟩
    rw [Finset.sum_insert h307T, hsum]; omega

private lemma rest307_1_nodup : rest307_1List.Nodup := by decide
private lemma rest307_1_disj : ∀ e ∈ rest307_1List, e ∉ pref307List.toFinset := by decide
private lemma rest307_1_steps : checkSteps 3 rest307_1List 616 = true := by decide
private lemma rest307_1_sum : ∑ i ∈ (pref307List.toFinset ∪ rest307_1List.toFinset), i = 95487 := by
  have hdisj : Disjoint pref307List.toFinset rest307_1List.toFinset :=
    Finset.disjoint_right.mpr (fun e he => rest307_1_disj e (List.mem_toFinset.mp he))
  have hsum_r : ∑ i ∈ rest307_1List.toFinset, i = rest307_1List.sum := by
    simpa [List.map_id'] using List.sum_toFinset (fun i => i) rest307_1_nodup
  have hval : rest307_1List.sum = 94871 := by decide
  rw [Finset.sum_union hdisj, pref307_sum, hsum_r, hval]
private lemma rest307_1_sub :
    pref307List.toFinset ∪ rest307_1List.toFinset ⊆ (315 * 307 : ℕ).properDivisors := by
  have hall : (pref307List ++ rest307_1List).all (fun d => d ∣ 315 * 307 && d < 315 * 307) = true := by decide
  intro x hx
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append] at hx
  have h := List.all_eq_true.mp hall x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.mem_properDivisors.mpr h

private lemma covers_315_307 : Covers (315 * 307 : ℕ).properDivisors 3 (Usum (315 * 307) - 3) := by
  have hCov := covers_append_steps 3 rest307_1List pref307List.toFinset
    rest307_1_nodup rest307_1_disj (by rw [pref307_sum]; norm_num) covers_pref307
    (by rw [pref307_sum]; exact rest307_1_steps)
  have hU : Usum (315 * 307) = 95487 := by
    have h1 := Usum_add_self (show 0 < 315 * 307 by norm_num)
    have h307p : Nat.Prime 307 := by norm_num
    have hsq : sigma 1 307 = 308 := by
      simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum h307p 1
    rw [sigma_mul_of_coprime (by decide), sigma_315, hsq] at h1
    linarith
  rw [rest307_1_sum] at hCov
  rw [hU]
  exact covers_mono rest307_1_sub hCov

private lemma rest307_2_nodup : rest307_2List.Nodup := by decide
private lemma rest307_2_disj : ∀ e ∈ rest307_2List, e ∉ pref307List.toFinset := by decide
private lemma rest307_2_steps : checkSteps 3 rest307_2List 616 = true := by decide
private lemma rest307_2_sum : ∑ i ∈ (pref307List.toFinset ∪ rest307_2List.toFinset), i = 29315133 := by
  have hdisj : Disjoint pref307List.toFinset rest307_2List.toFinset :=
    Finset.disjoint_right.mpr (fun e he => rest307_2_disj e (List.mem_toFinset.mp he))
  have hsum_r : ∑ i ∈ rest307_2List.toFinset, i = rest307_2List.sum := by
    simpa [List.map_id'] using List.sum_toFinset (fun i => i) rest307_2_nodup
  have hval : rest307_2List.sum = 29314517 := by decide
  rw [Finset.sum_union hdisj, pref307_sum, hsum_r, hval]
private lemma rest307_2_sub :
    pref307List.toFinset ∪ rest307_2List.toFinset ⊆ (315 * 307 ^ 2 : ℕ).properDivisors := by
  have hall : (pref307List ++ rest307_2List).all (fun d => d ∣ 315 * 307 ^ 2 && d < 315 * 307 ^ 2) = true := by decide
  intro x hx
  rw [Finset.mem_union, List.mem_toFinset, List.mem_toFinset, ← List.mem_append] at hx
  have h := List.all_eq_true.mp hall x hx
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact Nat.mem_properDivisors.mpr h

private lemma covers_315_307sq :
    Covers (315 * 307 ^ 2 : ℕ).properDivisors 3 (Usum (315 * 307 ^ 2) - 3) := by
  have hCov := covers_append_steps 3 rest307_2List pref307List.toFinset
    rest307_2_nodup rest307_2_disj (by rw [pref307_sum]; norm_num) covers_pref307
    (by rw [pref307_sum]; exact rest307_2_steps)
  have hU : Usum (315 * 307 ^ 2) = 29315133 := by
    have h1 := Usum_add_self (show 0 < 315 * 307 ^ 2 by norm_num)
    have h307p : Nat.Prime 307 := by norm_num
    have hsq : sigma 1 (307 ^ 2) = 94557 := by
      rw [sigma_prime_pow_eq_geomSum h307p 2]; decide
    rw [sigma_mul_of_coprime (by decide), sigma_315, hsq] at h1
    linarith
  rw [rest307_2_sum] at hCov
  rw [hU]
  exact covers_mono rest307_2_sub hCov

private lemma mul3_le {a1 a2 a3 b1 b2 b3 : ℕ} (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) :
    a1 * a2 * a3 ≤ b1 * b2 * b3 := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3

private lemma mul4_le {a1 a2 a3 a4 b1 b2 b3 b4 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) :
    a1 * a2 * a3 * a4 ≤ b1 * b2 * b3 * b4 := Nat.mul_le_mul (mul3_le h1 h2 h3) h4

private lemma mul5_le {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) :
    a1 * a2 * a3 * a4 * a5 ≤ b1 * b2 * b3 * b4 * b5 := Nat.mul_le_mul (mul4_le h1 h2 h3 h4) h5

private lemma mul6_le {a1 a2 a3 a4 a5 a6 b1 b2 b3 b4 b5 b6 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) :
    a1 * a2 * a3 * a4 * a5 * a6 ≤ b1 * b2 * b3 * b4 * b5 * b6 :=
  Nat.mul_le_mul (mul5_le h1 h2 h3 h4 h5) h6

private lemma mul7_le {a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 : ℕ}
    (h1 : a1 ≤ b1) (h2 : a2 ≤ b2) (h3 : a3 ≤ b3) (h4 : a4 ≤ b4) (h5 : a5 ≤ b5) (h6 : a6 ≤ b6) (h7 : a7 ≤ b7) :
    a1 * a2 * a3 * a4 * a5 * a6 * a7 ≤ b1 * b2 * b3 * b4 * b5 * b6 * b7 :=
  Nat.mul_le_mul (mul6_le h1 h2 h3 h4 h5 h6) h7

private def hasSmallDiv (n : ℕ) : Bool :=
  (n % 2 == 0) || (n % 3 == 0) || (n % 5 == 0) || (n % 7 == 0) || (n % 11 == 0) ||
  (n % 13 == 0) || (n % 17 == 0) || (n % 19 == 0) || (n % 23 == 0)

private lemma not_prime_of_hasSmallDiv {n : ℕ} (h24 : 24 ≤ n) (h : hasSmallDiv n = true) :
    ¬ n.Prime := by
  intro hp
  simp only [hasSmallDiv, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;>
    (have hdvd := Nat.dvd_of_mod_eq_zero h
     rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega)

private def checkCompRange (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => hasSmallDiv start && checkCompRange (start + 1) k

private lemma checkCompRange_sound :
    ∀ k start, checkCompRange start k = true →
      ∀ p, p.Prime → 24 ≤ start → start ≤ p → p < start + k → False
  | 0, _, _, _, _, _, h1, h2 => by omega
  | k + 1, start, h, p, hp, h24, h1, h2 => by
    simp only [checkCompRange, Bool.and_eq_true] at h
    by_cases heq : p = start
    · subst heq; exact not_prime_of_hasSmallDiv h24 h.1 hp
    · exact checkCompRange_sound k (start + 1) h.2 p hp (by omega) (by omega) (by omega)

private lemma prime_ge_of_comp {p b : ℕ} (a : ℕ) (hp : p.Prime) (h24 : 24 ≤ a)
    (ha : a ≤ p) (hchk : checkCompRange a (b - a) = true) : b ≤ p := by
  by_contra hlt; push Not at hlt
  exact checkCompRange_sound (b - a) a hchk p hp h24 ha (by omega)

private lemma close_107_307 {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hn_lt : n < 10 ^ 21) (hab : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h107 : 107 ≤ q1) (h307 : q1 ≤ 307)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hdelta_ge6 : 6 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  by_contra hnotpp
  have hq1_le : q1 ≤ q1 ^ a1 := pow_ge_base ha1
  have hq2_le : q2 ≤ q2 ^ a2 := pow_ge_base ha2
  have hq3_le : q3 ≤ q3 ^ a3 := pow_ge_base ha3
  have hq4_le : q4 ≤ q4 ^ a4 := pow_ge_base ha4
  have hq5_le : q5 ≤ q5 ^ a5 := pow_ge_base ha5
  have hq6_le : q6 ≤ q6 ^ a6 := pow_ge_base ha6
  have hq2_lo : 109 ≤ q2 := prime_ge_of_comp 108 hq2 (by norm_num) (by omega) (by decide)
  have hq3_lo : 113 ≤ q3 := prime_ge_of_comp 110 hq3 (by norm_num) (by omega) (by decide)
  have hq4_lo : 127 ≤ q4 := prime_ge_of_comp 114 hq4 (by norm_num) (by omega) (by decide)
  have hq5_lo : 131 ≤ q5 := prime_ge_of_comp 128 hq5 (by norm_num) (by omega) (by decide)
  -- Product upper bounds on q2, q3, q4, q5
  have hprod_le : 315 * q1 * q2 * q3 * q4 * q5 * q6 < 10 ^ 21 := by
    have hle : 315 * q1 * q2 * q3 * q4 * q5 * q6 ≤ n := by
      rw [hn_eq]; exact mul7_le le_rfl hq1_le hq2_le hq3_le hq4_le hq5_le hq6_le
    omega
  have hq2_hi : q2 < 2000 := by
    by_contra hge; push Not at hge
    have h1 := mul7_le (le_refl 315) h107 hge (by omega : 2000 ≤ q3) (by omega : 2000 ≤ q4)
      (by omega : 2000 ≤ q5) (by omega : 2000 ≤ q6)
    omega
  have hq3_hi : q3 < 4100 := by
    by_contra hge; push Not at hge
    have h1 := mul7_le (le_refl 315) h107 hq2_lo hge (by omega : 4100 ≤ q4)
      (by omega : 4100 ≤ q5) (by omega : 4100 ≤ q6)
    omega
  have hq4_hi : q4 < 14000 := by
    by_contra hge; push Not at hge
    have h1 := mul7_le (le_refl 315) h107 hq2_lo hq3_lo hge (by omega : 14000 ≤ q5) (by omega : 14000 ≤ q6)
    omega
  have hq5_hi : q5 < 140000 := by
    by_contra hge; push Not at hge
    have h1 := mul7_le (le_refl 315) h107 hq2_lo hq3_lo hq4_lo hge (by omega : 140000 ≤ q6)
    omega
  -- Coverage of d1 = 315 * q1^a1 on [3, U - 3]
  set d1 := 315 * q1 ^ a1
  have hd1_pos : 0 < d1 := Nat.mul_pos (by norm_num) (Nat.pow_pos hq1.pos)
  have hCov1 : Covers d1.properDivisors 3 (Usum d1 - 3) := by
    by_cases hle304 : q1 ≤ 304
    · exact covers_315_mul_prime_pow_le304 a1 hq1 h107 hle304 ha1
    · have hq1_ge307 : 307 ≤ q1 := prime_ge_of_comp 305 hq1 (by norm_num) (by omega) (by decide)
      have hq1_eq : q1 = 307 := by omega
      have ha1_le2 : a1 ≤ 2 := by
        by_contra hge; push Not at hge
        have hp3 : 307 ^ 3 ≤ q1 ^ a1 := by
          rw [hq1_eq]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        have hle : 315 * 307 ^ 3 * 308 * 309 * 310 * 311 * 312 ≤ n := by
          rw [hn_eq]
          exact mul7_le le_rfl hp3 (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      have ha1_cases : a1 = 1 ∨ a1 = 2 := by omega
      rcases ha1_cases with ha1_1 | ha1_2
      · have hd1_eq : d1 = 315 * 307 := by simp only [d1, hq1_eq, ha1_1, pow_one]
        rw [hd1_eq]; exact covers_315_307
      · have hd1_eq : d1 = 315 * 307 ^ 2 := by simp only [d1, hq1_eq, ha1_2]
        rw [hd1_eq]; exact covers_315_307sq
  have hUd1_ge : 33687 ≤ Usum d1 := by
    have hndvd1 : ¬ q1 ∣ 315 := by
      intro h; have := Nat.le_of_dvd (by norm_num) h
      have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
      rw [h315] at h
      rcases hq1.dvd_mul.mp h with h1 | h7
      · rcases hq1.dvd_mul.mp h1 with h2 | h5
        · rcases hq1.dvd_mul.mp h2 with h3 | h3
          · have := Nat.le_of_dvd (by norm_num) h3; omega
          · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h5; omega
      · have := Nat.le_of_dvd (by norm_num) h7; omega
    have hcop : (315 : ℕ).Coprime q1 := (hq1.coprime_iff_not_dvd.mpr hndvd1).symm
    have h1 : Usum (315 * q1) ≤ Usum d1 :=
      Usum_mono_dvd hd1_pos (mul_dvd_mul_left 315 (dvd_pow_self q1 (by omega)))
    have h2 := Usum_add_self (show 0 < 315 * q1 by positivity)
    have hsq : sigma 1 q1 = q1 + 1 := by
      simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq1 1
    rw [sigma_mul_of_coprime hcop, sigma_315, hsq] at h2
    omega
  -- Helper: prime > 7 does not divide 315 * smaller prime powers
  have hndvd_315 : ∀ {p : ℕ}, p.Prime → 107 ≤ p → ¬ p ∣ 315 := by
    intro p hp hp107 h
    have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315] at h
    rcases hp.dvd_mul.mp h with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hndvd_pow : ∀ {p q a : ℕ}, p.Prime → q.Prime → q < p → ¬ p ∣ q ^ a := by
    intro p q a hp hq hlt h
    have h1 := hp.dvd_of_dvd_pow h
    have h2 := Nat.le_of_dvd hq.pos h1
    omega
  -- Extend to d2, d3, d4, d5
  set d2 := d1 * q2 ^ a2
  have hndvd2 : ¬ q2 ∣ d1 := fun h => by
    rcases hq2.dvd_mul.mp h with h1 | h2
    · exact hndvd_315 hq2 (by omega) h1
    · exact hndvd_pow hq2 hq1 h12 h2
  have hCov2 : Covers d2.properDivisors 3 (Usum d2 - 3) :=
    covers_mul_prime_pow_315 a2 hd1_pos (dvd_mul_right 315 _) (by omega)
      hq2 (by omega) (by omega) (by omega) hndvd2 hCov1
  have hd2_pos : 0 < d2 := Nat.mul_pos hd1_pos (Nat.pow_pos hq2.pos)
  have hUd2_ge : 3500000 ≤ Usum d2 := by
    have hd2_ge : 315 * 107 * 109 ≤ d2 := mul3_le le_rfl (by omega) (by omega)
    have h1 := Usum_ge_103_105_of_315_dvd hd2_pos (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _)
    omega
  set d3 := d2 * q3 ^ a3
  have hndvd3 : ¬ q3 ∣ d2 := fun h => by
    rcases hq3.dvd_mul.mp h with h1 | h2
    · rcases hq3.dvd_mul.mp h1 with h1a | h1b
      · exact hndvd_315 hq3 (by omega) h1a
      · exact hndvd_pow hq3 hq1 (by omega) h1b
    · exact hndvd_pow hq3 hq2 h23 h2
  have hCov3 : Covers d3.properDivisors 3 (Usum d3 - 3) :=
    covers_mul_prime_pow_315 a3 hd2_pos (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) (by omega)
      hq3 (by omega) (by omega) (by omega) hndvd3 hCov2
  have hd3_pos : 0 < d3 := Nat.mul_pos hd2_pos (Nat.pow_pos hq3.pos)
  have hUd3_ge : 400000000 ≤ Usum d3 := by
    have hd3_ge : 315 * 107 * 109 * 113 ≤ d3 := mul4_le le_rfl (by omega) (by omega) (by omega)
    have h1 := Usum_ge_103_105_of_315_dvd hd3_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) _)
    omega
  set d4 := d3 * q4 ^ a4
  have hndvd4 : ¬ q4 ∣ d3 := fun h => by
    rcases hq4.dvd_mul.mp h with h1 | h2
    · rcases hq4.dvd_mul.mp h1 with h1a | h1b
      · rcases hq4.dvd_mul.mp h1a with h1aa | h1ab
        · exact hndvd_315 hq4 (by omega) h1aa
        · exact hndvd_pow hq4 hq1 (by omega) h1ab
      · exact hndvd_pow hq4 hq2 (by omega) h1b
    · exact hndvd_pow hq4 hq3 h34 h2
  have hCov4 : Covers d4.properDivisors 3 (Usum d4 - 3) :=
    covers_mul_prime_pow_315 a4 hd3_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) _) (by omega)
      hq4 (by omega) (by omega) (by omega) hndvd4 hCov3
  have hd4_pos : 0 < d4 := Nat.mul_pos hd3_pos (Nat.pow_pos hq4.pos)
  have hUd4_ge : 50000000000 ≤ Usum d4 := by
    have hd4_ge : 315 * 107 * 109 * 113 * 127 ≤ d4 := mul5_le le_rfl (by omega) (by omega) (by omega) (by omega)
    have h1 := Usum_ge_103_105_of_315_dvd hd4_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) _) _)
    omega
  set d5 := d4 * q5 ^ a5
  have hndvd5 : ¬ q5 ∣ d4 := fun h => by
    rcases hq5.dvd_mul.mp h with h1 | h2
    · rcases hq5.dvd_mul.mp h1 with h1a | h1b
      · rcases hq5.dvd_mul.mp h1a with h1aa | h1ab
        · rcases hq5.dvd_mul.mp h1aa with h1aaa | h1aab
          · exact hndvd_315 hq5 (by omega) h1aaa
          · exact hndvd_pow hq5 hq1 (by omega) h1aab
        · exact hndvd_pow hq5 hq2 (by omega) h1ab
      · exact hndvd_pow hq5 hq3 (by omega) h1b
    · exact hndvd_pow hq5 hq4 h45 h2
  have hCov5 : Covers d5.properDivisors 3 (Usum d5 - 3) :=
    covers_mul_prime_pow_315 a5 hd4_pos
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) _) _)
      (by omega) hq5 (by omega) (by omega) (by omega) hndvd5 hCov4
  have hd5_pos : 0 < d5 := Nat.mul_pos hd4_pos (Nat.pow_pos hq5.pos)
  have hd5_ge : 6000000000000 ≤ d5 := by
    have : 315 * 107 * 109 * 113 * 127 * 131 ≤ d5 :=
      mul6_le le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    exact le_trans (by norm_num) this
  have hndvd6 : ¬ q6 ∣ d5 := fun h => by
    rcases hq6.dvd_mul.mp h with h1 | h2
    · rcases hq6.dvd_mul.mp h1 with h1a | h1b
      · rcases hq6.dvd_mul.mp h1a with h1aa | h1ab
        · rcases hq6.dvd_mul.mp h1aa with h1aaa | h1aab
          · rcases hq6.dvd_mul.mp h1aaa with h1aaaa | h1aaab
            · exact hndvd_315 hq6 (by omega) h1aaaa
            · exact hndvd_pow hq6 hq1 (by omega) h1aaab
          · exact hndvd_pow hq6 hq2 (by omega) h1aab
        · exact hndvd_pow hq6 hq3 (by omega) h1ab
      · exact hndvd_pow hq6 hq4 (by omega) h1b
    · exact hndvd_pow hq6 hq5 h56 h2
  -- Ratio6Divs (d5 / 3)
  have hd5_div3 : d5 / 3 = 105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
    have hmul : d5 = 3 * (105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
      simp only [d5, d4, d3, d2, d1]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
  have hRat5 : Ratio6Divs (d5 / 3) := by
    rw [hd5_div3]
    have r1 : Ratio6Divs (105 * q1 ^ a1) := Ratio6Divs_105.mul_pow (by omega) (by omega) a1
    have r2 : Ratio6Divs (105 * q1 ^ a1 * q2 ^ a2) := r1.mul_pow (by omega) (by
      have := Nat.mul_le_mul_left 105 (show 107 ≤ q1 ^ a1 by omega); omega) a2
    have r3 : Ratio6Divs (105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3) := r2.mul_pow (by omega) (by
      have := mul3_le (le_refl 105) (show 107 ≤ q1 ^ a1 by omega) (show 109 ≤ q2 ^ a2 by omega); omega) a3
    have r4 : Ratio6Divs (105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4) := r3.mul_pow (by omega) (by
      have := mul4_le (le_refl 105) (show 107 ≤ q1 ^ a1 by omega) (show 109 ≤ q2 ^ a2 by omega)
        (show 113 ≤ q3 ^ a3 by omega); omega) a4
    exact r4.mul_pow (by omega) (by
      have := mul5_le (le_refl 105) (show 107 ≤ q1 ^ a1 by omega) (show 109 ≤ q2 ^ a2 by omega)
        (show 113 ≤ q3 ^ a3 by omega) (show 127 ≤ q4 ^ a4 by omega); omega) a5
  have h2q6 : 2 * q6 ≤ d5 := by
    have h1 : d5 * q6 ≤ n := by
      rw [hn_eq]; exact Nat.mul_le_mul_left d5 hq6_le
    have h2 : 2 * (d5 * q6) < 2 * 10 ^ 21 := by omega
    have h3 : 2 * 10 ^ 21 ≤ d5 * d5 := by
      have : 6000000000000 * 6000000000000 ≤ d5 * d5 := Nat.mul_le_mul hd5_ge hd5_ge
      omega
    have h4 : d5 * (2 * q6) ≤ d5 * d5 := by linarith
    exact Nat.le_of_mul_le_mul_left h4 hd5_pos
  have h315_d5 : 315 ∣ d5 := by
    simp only [d5, d4, d3, d2, d1]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_right 315 _) _) _) _) _
  have hn_d5 : n = d5 * q6 ^ a6 := hn_eq
  have hlt3 := delta_lt_L_of_weird_ratio6 hd5_pos h315_d5 (by omega) hCov5 hRat5
    hq6 (by omega) h2q6 hndvd6 ha6 (hn_d5 ▸ hab) (hn_d5 ▸ hnotpp) (hn_d5 ▸ hdef)
  rw [← hn_d5] at hlt3
  omega

/- ### Part 5: Pure Abundancy Cutoff (`q₁ ≥ 617`, `q₂ ≤ 788`, `q₃ ≤ 1270`) -/

private lemma abundancy_6_contra {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (p1 p2 p3 p4 p5 p6 : ℕ)
    (hab : n.Abundant)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (hp1 : 2 ≤ p1) (hp2 : 2 ≤ p2) (hp3 : 2 ≤ p3) (hp4 : 2 ≤ p4) (hp5 : 2 ≤ p5) (hp6 : 2 ≤ p6)
    (h1 : p1 ≤ q1) (h2 : p2 ≤ q2) (h3 : p3 ≤ q3) (h4 : p4 ≤ q4) (h5 : p5 ≤ q5) (h6 : p6 ≤ q6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)
    (hnum : 624 * (p1 * p2 * p3 * p4 * p5 * p6) ≤
            630 * ((p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1))) : False := by
  have hn_pos : 0 < n := by
    rw [hn_eq]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
      (by norm_num) (Nat.pow_pos hq1.pos)) (Nat.pow_pos hq2.pos)) (Nat.pow_pos hq3.pos))
      (Nat.pow_pos hq4.pos)) (Nat.pow_pos hq5.pos)) (Nat.pow_pos hq6.pos)
  have h2n : 2 * n < sigma 1 n := (abundant_iff_two_mul_lt_sigma hn_pos).mp hab
  have b1 := geomSum_lt_bound hp1 h1 (a := a1)
  have b2 := geomSum_lt_bound hp2 h2 (a := a2)
  have b3 := geomSum_lt_bound hp3 h3 (a := a3)
  have b4 := geomSum_lt_bound hp4 h4 (a := a4)
  have b5 := geomSum_lt_bound hp5 h5 (a := a5)
  have b6 := geomSum_lt_bound hp6 h6 (a := a6)
  have hprod := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
    (Nat.mul_lt_mul'' b1 b2) b3) b4) b5) b6
  set D := (p1 - 1) * (p2 - 1) * (p3 - 1) * (p4 - 1) * (p5 - 1) * (p6 - 1)
  set N := p1 * p2 * p3 * p4 * p5 * p6
  set Q := q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6
  have hL : sigma 1 n * D = 624 * ((geomSum q1 a1 * (p1 - 1)) * (geomSum q2 a2 * (p2 - 1)) *
      (geomSum q3 a3 * (p3 - 1)) * (geomSum q4 a4 * (p4 - 1)) *
      (geomSum q5 a5 * (p5 - 1)) * (geomSum q6 a6 * (p6 - 1))) := by
    rw [hsig_eq]; dsimp only [D]; ring
  have hR : 624 * ((q1 ^ a1 * p1) * (q2 ^ a2 * p2) * (q3 ^ a3 * p3) *
      (q4 ^ a4 * p4) * (q5 ^ a5 * p5) * (q6 ^ a6 * p6)) = 624 * N * Q := by
    dsimp only [N, Q]; ring
  have hsigD : sigma 1 n * D < 624 * N * Q := by
    rw [hL, ← hR]; exact Nat.mul_lt_mul_of_pos_left hprod (by norm_num)
  have h2nD : 2 * n * D = 630 * D * Q := by
    rw [hn_eq]; dsimp only [Q]; ring
  have hlt : sigma 1 n * D < 2 * n * D :=
    lt_of_lt_of_le hsigD (by rw [h2nD]; exact Nat.mul_le_mul_right Q hnum)
  exact lt_asymm h2n (Nat.lt_of_mul_lt_mul_right hlt)

private lemma close_ge617 {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hab : n.Abundant)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h617 : 617 ≤ q1)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) : False := by
  have hq2_lo : 619 ≤ q2 := prime_ge_of_comp 618 hq2 (by norm_num) (by omega) (by decide)
  have hq3_lo : 631 ≤ q3 := prime_ge_of_comp 620 hq3 (by norm_num) (by omega) (by decide)
  have hq4_lo : 641 ≤ q4 := prime_ge_of_comp 632 hq4 (by norm_num) (by omega) (by decide)
  have hq5_lo : 643 ≤ q5 := prime_ge_of_comp 642 hq5 (by norm_num) (by omega) (by decide)
  have hq6_lo : 647 ≤ q6 := prime_ge_of_comp 644 hq6 (by norm_num) (by omega) (by decide)
  exact abundancy_6_contra 617 619 631 641 643 647 hab hq1 hq2 hq3 hq4 hq5 hq6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h617 hq2_lo hq3_lo hq4_lo hq5_lo hq6_lo hn_eq hsig_eq (by decide)

/- ### Part 6: Algebraic Coverage (`L = 11500`) for `311 ≤ q₁ ≤ 613` -/

private lemma abundancy_q2_le_788 {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hab : n.Abundant)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h311 : 311 ≤ q1) (_h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) : q2 ≤ 788 := by
  by_contra hgt; push Not at hgt
  exact abundancy_6_contra 311 789 789 789 789 789 hab hq1 hq2 hq3 hq4 hq5 hq6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h311 (by omega) (by omega) (by omega) (by omega) (by omega) hn_eq hsig_eq (by decide)

private lemma abundancy_q3_le_1270 {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hab : n.Abundant)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h311 : 311 ≤ q1) (h12 : q1 < q2) (_h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) : q3 ≤ 1270 := by
  by_contra hgt; push Not at hgt
  have hq2_lo : 313 ≤ q2 := prime_ge_of_comp 312 hq2 (by norm_num) (by omega) (by decide)
  exact abundancy_6_contra 311 313 1271 1271 1271 1271 hab hq1 hq2 hq3 hq4 hq5 hq6
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    h311 hq2_lo (by omega) (by omega) (by omega) (by omega) hn_eq hsig_eq (by decide)

private def S0Finset (qa qb : ℕ) : Finset ℕ :=
  (315 : ℕ).divisors ∪ (315 : ℕ).divisors.image (qa * ·) ∪ (315 : ℕ).divisors.image (qb * ·)

private lemma S0_sum_repr {qa qb a b c : ℕ}
    (hqa : qa.Prime) (hqb : qb.Prime) (hqa_lo : 311 ≤ qa) (hlt : qa < qb)
    (ha : in315 a = true) (hb : in315 b = true) (hc : in315 c = true) :
    ∃ T ⊆ S0Finset qa qb, ∑ i ∈ T, i = a * qa + b * qb + c := by
  have hndvd_315 : ∀ {p : ℕ}, p.Prime → 311 ≤ p → ¬ p ∣ 315 := by
    intro p hp hp311 h
    have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315] at h
    rcases hp.dvd_mul.mp h with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hqa_ndvd : ¬ qa ∣ 315 := hndvd_315 hqa hqa_lo
  have hqb_ndvd : ¬ qb ∣ 315 := hndvd_315 hqb (by omega)
  rcases in315_sound ha with ⟨Ta, hTa, hTa_sum⟩
  rcases in315_sound hb with ⟨Tb, hTb, hTb_sum⟩
  rcases in315_sound hc with ⟨Tc, hTc, hTc_sum⟩
  have hdisj_ca : Disjoint Tc (Ta.image (qa * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxc hxa
    rcases Finset.mem_image.mp hxa with ⟨y, _, rfl⟩
    exact hqa_ndvd (dvd_trans ⟨y, rfl⟩ (Nat.mem_divisors.mp (hTc hxc)).1)
  have hdisj_cb : Disjoint Tc (Tb.image (qb * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxc hxb
    rcases Finset.mem_image.mp hxb with ⟨y, _, rfl⟩
    exact hqb_ndvd (dvd_trans ⟨y, rfl⟩ (Nat.mem_divisors.mp (hTc hxc)).1)
  have hdisj_ab : Disjoint (Ta.image (qa * ·)) (Tb.image (qb * ·)) := by
    rw [Finset.disjoint_left]
    intro x hxa hxb
    rcases Finset.mem_image.mp hxa with ⟨ya, hya, rfl⟩
    rcases Finset.mem_image.mp hxb with ⟨yb, _, heq⟩
    have hqb_dvd : qb ∣ qa * ya := ⟨yb, heq.symm⟩
    rcases hqb.dvd_mul.mp hqb_dvd with h1 | h2
    · have := Nat.le_of_dvd hqa.pos h1; omega
    · exact hqb_ndvd (dvd_trans h2 (Nat.mem_divisors.mp (hTa hya)).1)
  refine ⟨Tc ∪ Ta.image (qa * ·) ∪ Tb.image (qb * ·), ?_, ?_⟩
  · apply Finset.union_subset
    · apply Finset.union_subset
      · exact Finset.Subset.trans hTc (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left)
      · exact Finset.Subset.trans (Finset.image_subset_image hTa)
          (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left)
    · exact Finset.Subset.trans (Finset.image_subset_image hTb) Finset.subset_union_right
  · rw [Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_cb, hdisj_ab⟩),
        Finset.sum_union hdisj_ca,
        Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hqa.pos h),
        Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hqb.pos h),
        ← Finset.mul_sum, ← Finset.mul_sum, hTa_sum, hTb_sum, hTc_sum]
    ring

private lemma in315_good_or_shift {qa c : ℕ} (hqa : qa.Prime) (hqa_lo : 311 ≤ qa) (hqa_hi : qa ≤ 613)
    (hc : c < qa) :
    (in315 c = true ∨ in315 (c + qa) = true) ∨
    (qa = 311 ∧ c = 2) ∨ (313 ≤ qa ∧ 307 ≤ c ∧ c ≤ 317) := by
  by_cases h1 : in315 c = true
  · exact Or.inl (Or.inl h1)
  by_cases h2 : in315 (c + qa) = true
  · exact Or.inl (Or.inr h2)
  have hbad : c = 2 ∨ c = 307 ∨ c = 317 ∨ (310 ≤ c ∧ c ≤ 314) := by
    simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
      Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1
    omega
  rcases hbad with rfl | rfl | rfl | ⟨hlo, hhi⟩
  · by_cases h311 : qa = 311
    · exact Or.inr (Or.inl ⟨h311, rfl⟩)
    · exfalso; apply h2
      have h312 : qa ≠ 312 := fun h => by subst h; exact absurd hqa (by norm_num)
      simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      have h315 : qa ≠ 315 := fun h => by subst h; exact absurd hqa (by norm_num)
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, Or.inr (by omega)⟩
  · by_cases h311 : qa = 311
    · exfalso; apply h2; subst h311; decide
    · have h312 : qa ≠ 312 := fun h => by subst h; exact absurd hqa (by norm_num)
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  · have h312 : qa ≠ 312 := fun h => by subst h; exact absurd hqa (by norm_num)
    exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  · by_cases h311 : qa = 311
    · exfalso; apply h2; subst h311; have hc310 : c = 310 := by omega
      subst hc310; decide
    · have h312 : qa ≠ 312 := fun h => by subst h; exact absurd hqa (by norm_num)
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)


private lemma in315_of_range_lo {x : ℕ} (h1 : 3 ≤ x) (h2 : x ≤ 306) : in315 x = true := by
  simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, Or.inl (by omega)⟩

private lemma in315_of_range_hi {x : ℕ} (h1 : 318 ≤ x) (h2 : x ≤ 621) : in315 x = true := by
  simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
    Bool.and_eq_false_iff, decide_eq_false_iff_not]
  refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, Or.inr (by omega)⟩

private def hiChk (q1 q2 : ℕ) : ℕ :=
  let r := q2 % q1
  if q1 == 311 || q1 == 313 || (10 < r && r < q1 - 10) then 4 * q1 + q2
  else 4 * q1 + 11 * q2

private lemma mod_sub_eq_of_lt {qa y r : ℕ} (hy : y < qa) (hr : r < qa) :
    (y + qa - r) % qa = if r ≤ y then y - r else y + qa - r := by
  split_ifs with h
  · have : y + qa - r = (y - r) + qa := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact Nat.mod_eq_of_lt (by omega)

private lemma pigeon_good_b {qa qb x : ℕ}
    (hqa : qa.Prime) (hqb : qb.Prime) (hqa_lo : 311 ≤ qa) (hqa_hi : qa ≤ 613)
    (hlt : qa < qb) (hx_lo : hiChk qa qb ≤ x) :
    ∃ b, (b = 0 ∨ b = 1 ∨ b = 11) ∧ b * qb ≤ x ∧
      (let rem := x - b * qb
       let a := rem / qa
       let c := rem % qa
       4 ≤ a ∧ (in315 c = true ∨ in315 (c + qa) = true)) := by
  have hr_pos : 0 < qb % qa := by
    by_contra h0
    have hdvd : qa ∣ qb := Nat.dvd_of_mod_eq_zero (by omega)
    rcases hqb.eq_one_or_self_of_dvd qa hdvd with h1 | h2
    · omega
    · omega
  have hr_lt : qb % qa < qa := Nat.mod_lt qb hqa.pos
  set r := qb % qa
  -- Relation between (x - b*qb) % qa and c0 = x % qa
  have hmod_step : ∀ b, b * qb ≤ x → ((x - b * qb) % qa + b * r) % qa = x % qa := by
    intro b hle
    have h1 : (x - b * qb) + b * qb = x := Nat.sub_add_cancel hle
    calc ((x - b * qb) % qa + b * r) % qa
        = ((x - b * qb) % qa + (b * (qb % qa)) % qa) % qa := by rw [Nat.add_mod_mod]
      _ = ((x - b * qb) % qa + (b * qb) % qa) % qa := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = ((x - b * qb) + b * qb) % qa := (Nat.add_mod _ _ _).symm
      _ = x % qa := by rw [h1]
  have hfast : ∀ b, (b = 0 ∨ b = 1) → hiChk qa qb ≤ x → b * qb ≤ x ∧ 4 ≤ (x - b * qb) / qa := by
    intro b hb hlo
    have hle_hi : 4 * qa + qb ≤ hiChk qa qb := by
      simp only [hiChk]; split_ifs <;> omega
    have hbq : b * qb ≤ qb := by rcases hb with rfl | rfl <;> omega
    refine ⟨by omega, ?_⟩
    exact (Nat.le_div_iff_mul_le hqa.pos).mpr (by omega)
  by_cases h0 : in315 (x % qa) = true ∨ in315 (x % qa + qa) = true
  · have hf := hfast 0 (Or.inl rfl) hx_lo
    exact ⟨0, Or.inl rfl, hf.1, by simpa using hf.2, by simpa using h0⟩
  by_cases h1 : in315 ((x - qb) % qa) = true ∨ in315 ((x - qb) % qa + qa) = true
  · have hf := hfast 1 (Or.inr rfl) hx_lo
    exact ⟨1, Or.inr (Or.inl rfl), hf.1, by simpa using hf.2, by simpa using h1⟩
  -- Neither b=0 nor b=1 works!
  have hf1 := hfast 1 (Or.inr rfl) hx_lo
  set c0 := x % qa
  set c1 := (x - qb) % qa
  have hc0_lt : c0 < qa := Nat.mod_lt x hqa.pos
  have hc1_lt : c1 < qa := Nat.mod_lt (x - qb) hqa.pos
  have hrel1 : (c1 + r) % qa = c0 := by
    simpa [c1, c0] using hmod_step 1 (by simpa using hf1.1)
  have hbad0 := in315_good_or_shift hqa hqa_lo hqa_hi hc0_lt
  have hbad1 := in315_good_or_shift hqa hqa_lo hqa_hi hc1_lt
  rcases hbad0 with hg0 | ⟨hq311, hc0_2⟩ | ⟨hqa313, hc0_lo, hc0_hi⟩
  · exact absurd hg0 h0
  · -- qa = 311: c0 = 2 and c1 = 2 forces r = 0
    rcases hbad1 with hg1 | ⟨_, hc1_2⟩ | ⟨h313, _, _⟩
    · exact absurd hg1 h1
    · rw [hc0_2, hc1_2] at hrel1
      have : (2 + r) % qa = 2 + r ∨ (2 + r) % qa = 2 + r - qa := by
        by_cases h : 2 + r < qa
        · exact Or.inl (Nat.mod_eq_of_lt h)
        · exact Or.inr (by
            calc (2 + r) % qa = ((2 + r - qa) + qa) % qa := by congr 1; omega
              _ = (2 + r - qa) % qa := Nat.add_mod_right _ _
              _ = 2 + r - qa := Nat.mod_eq_of_lt (by omega))
      omega
    · omega
  · -- 313 <= qa: c0, c1 in [307, 317]
    rcases hbad1 with hg1 | ⟨h311, _⟩ | ⟨_, hc1_lo, hc1_hi⟩
    · exact absurd hg1 h1
    · omega
    · -- First rule out qa = 313 (only c = 312 fails in315 c || in315 (c + 313))
      by_cases hq313 : qa = 313
      · exfalso
        have honly : ∀ c, c < 313 → ¬(in315 c = true ∨ in315 (c + 313) = true) → c = 312 := by
          intro c hclt hnot
          have hbad : c = 2 ∨ c = 307 ∨ c = 317 ∨ (310 ≤ c ∧ c ≤ 314) := by
            by_contra hnb
            apply hnot; left
            simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
              decide_eq_true_eq, Bool.and_eq_false_iff, decide_eq_false_iff_not]
            refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩
            by_cases hlt310 : c < 310
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          rcases hbad with rfl | rfl | rfl | ⟨hlo, hhi⟩
          · exact absurd (Or.inr (by decide)) hnot
          · exact absurd (Or.inr (by decide)) hnot
          · omega
          · interval_cases c
            · exact absurd (Or.inr (by decide)) hnot
            · exact absurd (Or.inr (by decide)) hnot
            · rfl
        have hc0_312 := honly c0 (by omega) (by simpa [hq313] using h0)
        have hc1_312 := honly c1 (by omega) (by simpa [hq313] using h1)
        rw [hc0_312, hc1_312, hq313] at hrel1
        have : (312 + r) % 313 = r - 1 := by
          have : 312 + r = (r - 1) + 313 := by omega
          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      -- Now 314 <= qa and c0, c1 in [307, 317] => r <= 10 or r >= qa - 10!
      have hr_near : r ≤ 10 ∨ qa - 10 ≤ r := by
        by_cases hsum : c1 + r < qa
        · rw [Nat.mod_eq_of_lt hsum] at hrel1; omega
        · have hmod : (c1 + r) % qa = c1 + r - qa := by
            calc (c1 + r) % qa = ((c1 + r - qa) + qa) % qa := by congr 1; omega
              _ = (c1 + r - qa) % qa := Nat.add_mod_right _ _
              _ = c1 + r - qa := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hrel1; omega
      -- Therefore hiChk qa qb = 4 * qa + 11 * qb!
      have hhi_eq : hiChk qa qb = 4 * qa + 11 * qb := by
        simp only [hiChk]
        have hf : (qa == 311 || qa == 313 || (10 < r && r < qa - 10)) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, Bool.and_eq_false_iff,
            decide_eq_false_iff_not]
          exact ⟨⟨by omega, by omega⟩, by omega⟩
        rw [hf]; rfl
      have h11_le : 11 * qb ≤ x := by omega
      have ha11 : 4 ≤ (x - 11 * qb) / qa :=
        (Nat.le_div_iff_mul_le hqa.pos).mpr (by omega)
      refine ⟨11, Or.inr (Or.inr rfl), h11_le, ha11, ?_⟩
      set c11 := (x - 11 * qb) % qa
      have hc11_lt : c11 < qa := Nat.mod_lt _ hqa.pos
      have hrel11 : (c11 + 11 * r) % qa = c0 := hmod_step 11 h11_le
      rcases in315_good_or_shift hqa hqa_lo hqa_hi hc11_lt with hg11 | ⟨h311, _⟩ | ⟨_, hc11_lo, hc11_hi⟩
      · exact hg11
      · omega
      · exfalso
        rcases hr_near with hr_small | hr_big
        · -- 1 <= r <= 10 => 11 <= 11*r <= 110 < qa - 10
          by_cases hsum : c11 + 11 * r < qa
          · rw [Nat.mod_eq_of_lt hsum] at hrel11; omega
          · have hmod : (c11 + 11 * r) % qa = c11 + 11 * r - qa := by
              calc (c11 + 11 * r) % qa = ((c11 + 11 * r - qa) + qa) % qa := by congr 1; omega
                _ = (c11 + 11 * r - qa) % qa := Nat.add_mod_right _ _
                _ = c11 + 11 * r - qa := Nat.mod_eq_of_lt (by omega)
            rw [hmod] at hrel11; omega
        · -- qa - 10 <= r <= qa - 1 => s = qa - r in [1, 10], 11*r = 11*qa - 11*s
          set s := qa - r
          have hs1 : 1 ≤ s := by omega
          have hs10 : s ≤ 10 := by omega
          have h11r : c11 + 11 * r = (c11 + qa - 11 * s) + 10 * qa := by omega
          rw [h11r, Nat.add_mul_mod_self_right] at hrel11
          by_cases hsum : c11 + qa - 11 * s < qa
          · rw [Nat.mod_eq_of_lt hsum] at hrel11; omega
          · have hmod : (c11 + qa - 11 * s) % qa = c11 - 11 * s := by
              have : c11 + qa - 11 * s = (c11 - 11 * s) + qa := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hmod] at hrel11; omega

private lemma covers_S0_pigeon {qa qb : ℕ}
    (hqa : qa.Prime) (hqb : qb.Prime) (hqa_lo : 311 ≤ qa) (hqa_hi : qa ≤ 613)
    (hlt : qa < qb) :
    Covers (S0Finset qa qb) (hiChk qa qb) (307 * qa - 1) := by
  intro x hx_lo hx_hi
  rcases pigeon_good_b hqa hqb hqa_lo hqa_hi hlt hx_lo with ⟨b, hb_cases, hbq, ha4, hgood⟩
  set rem := x - b * qb
  set a := rem / qa
  set c := rem % qa
  have hrem_eq : a * qa + c = rem := by
    rw [mul_comm]; exact Nat.div_add_mod rem qa
  have ha_hi : a ≤ 306 := by
    have : rem < 307 * qa := by omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hqa.pos).mpr (by omega))
  have hb_in : in315 b = true := by
    rcases hb_cases with rfl | rfl | rfl <;> decide
  rcases hgood with hc_in | hcq_in
  · have ha_in : in315 a = true := in315_of_range_lo (by omega) ha_hi
    rcases S0_sum_repr hqa hqb hqa_lo hlt ha_in hb_in hc_in with ⟨T, hT, hsum⟩
    refine ⟨T, hT, ?_⟩; omega
  · have ha1_in : in315 (a - 1) = true := in315_of_range_lo (by omega) (by omega)
    rcases S0_sum_repr hqa hqb hqa_lo hlt ha1_in hb_in hcq_in with ⟨T, hT, hsum⟩
    refine ⟨T, hT, ?_⟩
    have : (a - 1) * qa + (c + qa) = a * qa + c := by
      have h1 : (a - 1) * qa + qa = (a - 1 + 1) * qa := by ring
      rw [Nat.sub_add_cancel (by omega)] at h1
      omega
    omega

private lemma S0_sum_eq {qa qb : ℕ} (hqa : qa.Prime) (hqb : qb.Prime)
    (hqa_lo : 311 ≤ qa) (hlt : qa < qb) :
    ∑ i ∈ S0Finset qa qb, i = 624 * (1 + qa + qb) := by
  have hndvd_315 : ∀ {p : ℕ}, p.Prime → 311 ≤ p → ¬ p ∣ 315 := by
    intro p hp hp311 h
    have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315] at h
    rcases hp.dvd_mul.mp h with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hqa_ndvd : ¬ qa ∣ 315 := hndvd_315 hqa hqa_lo
  have hqb_ndvd : ¬ qb ∣ 315 := hndvd_315 hqb (by omega)
  have hdisj_12 : Disjoint (315 : ℕ).divisors ((315 : ℕ).divisors.image (qa * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
    exact hqa_ndvd (dvd_trans ⟨y, rfl⟩ (Nat.mem_divisors.mp hx1).1)
  have hdisj_13 : Disjoint (315 : ℕ).divisors ((315 : ℕ).divisors.image (qb * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx2 with ⟨y, _, rfl⟩
    exact hqb_ndvd (dvd_trans ⟨y, rfl⟩ (Nat.mem_divisors.mp hx1).1)
  have hdisj_23 : Disjoint ((315 : ℕ).divisors.image (qa * ·)) ((315 : ℕ).divisors.image (qb * ·)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨ya, hya, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨yb, _, heq⟩
    rcases hqb.dvd_mul.mp ⟨yb, heq.symm⟩ with h1 | h2
    · have := Nat.le_of_dvd hqa.pos h1; omega
    · exact hqb_ndvd (dvd_trans h2 (Nat.mem_divisors.mp hya).1)
  have hsum315 : ∑ i ∈ (315 : ℕ).divisors, i = 624 := by
    rw [← sigma_one_apply]; exact sigma_315
  rw [S0Finset, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩),
      Finset.sum_union hdisj_12,
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hqa.pos h),
      Finset.sum_image (fun x _ y _ h => Nat.eq_of_mul_eq_mul_left hqb.pos h),
      ← Finset.mul_sum, ← Finset.mul_sum, hsum315]
  ring

private lemma covers_S0_shift_b0 {qa qb b0 : ℕ}
    (hqa : qa.Prime) (hqb : qb.Prime) (hqa_lo : 311 ≤ qa) (hqa_hi : qa ≤ 613)
    (hlt : qa < qb)
    (hb0_ok : ∀ b, (b = 0 ∨ b = 1 ∨ b = 11) → in315 (b0 + b) = true) :
    Covers (S0Finset qa qb) (b0 * qb + hiChk qa qb) (b0 * qb + (307 * qa - 1)) := by
  intro x hx_lo hx_hi
  set y := x - b0 * qb
  rcases pigeon_good_b hqa hqb hqa_lo hqa_hi hlt (by omega : hiChk qa qb ≤ y) with
    ⟨b, hb_cases, hbq, ha4, hgood⟩
  set rem := y - b * qb
  set a := rem / qa
  set c := rem % qa
  have hrem_eq : a * qa + c = rem := by rw [mul_comm]; exact Nat.div_add_mod rem qa
  have ha_hi : a ≤ 306 := by
    have : rem < 307 * qa := by omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hqa.pos).mpr (by omega))
  have hb_in : in315 (b0 + b) = true := hb0_ok b hb_cases
  rcases hgood with hc_in | hcq_in
  · have ha_in : in315 a = true := in315_of_range_lo (by omega) ha_hi
    rcases S0_sum_repr hqa hqb hqa_lo hlt ha_in hb_in hc_in with ⟨T, hT, hsum⟩
    refine ⟨T, hT, ?_⟩
    have : (b0 + b) * qb = b0 * qb + b * qb := by ring
    omega
  · have ha1_in : in315 (a - 1) = true := in315_of_range_lo (by omega) (by omega)
    rcases S0_sum_repr hqa hqb hqa_lo hlt ha1_in hb_in hcq_in with ⟨T, hT, hsum⟩
    refine ⟨T, hT, ?_⟩
    have h1 : (a - 1) * qa + (c + qa) = a * qa + c := by
      have h1' : (a - 1) * qa + qa = (a - 1 + 1) * qa := by ring
      rw [Nat.sub_add_cancel (by omega)] at h1'
      omega
    have h2 : (b0 + b) * qb = b0 * qb + b * qb := by ring
    omega

private lemma covers_S0_full {q1 q2 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (h311 : 311 ≤ q1) (h613 : q1 ≤ 613)
    (h12 : q1 < q2) (hq2_hi : q2 ≤ 788) :
    Covers (S0Finset q1 q2) 11500 (∑ i ∈ S0Finset q1 q2, i - 11500) := by
  have hhi_le : hiChk q1 q2 ≤ 11500 := by
    simp only [hiChk]; split_ifs <;> omega
  have hHalfCov : Covers (S0Finset q1 q2) 11500 (330 * q2 + (307 * q1 - 1)) := by
    intro x hlo hhi
    by_cases hc0 : x ≤ 307 * q1 - 1
    · exact covers_S0_pigeon hq1 hq2 h311 h613 h12 x (by omega) hc0
    · -- Choose b0 = (x - 11500) / q2; if b0 in [296, 317], clamp to 295 (span 83976 >> 23*788 = 18124!)
      let k := (x - 11500) / q2
      have hkq2_le : k * q2 ≤ x - 11500 := by
        rw [mul_comm]; exact Nat.mul_div_le (x - 11500) q2
      have hkq2_gt : x - 11500 < (k + 1) * q2 := by
        have h1 := Nat.div_add_mod (x - 11500) q2
        have h2 := Nat.mod_lt (x - 11500) hq2.pos
        have h3 : (k + 1) * q2 = q2 * ((x - 11500) / q2) + q2 := by dsimp only [k]; ring
        omega
      by_cases hk_le2 : k ≤ 2
      · have hmul : (k + 1) * q2 ≤ 3 * q2 := Nat.mul_le_mul_right q2 (by omega)
        exact covers_S0_pigeon hq1 hq2 h311 h613 h12 x (by omega) (by omega)
      by_cases hk_295 : k ≤ 295
      · have h1 : (k + 1) * q2 = k * q2 + q2 := by ring
        refine covers_S0_shift_b0 hq1 hq2 h311 h613 h12 (b0 := k) ?_ x (by omega) (by omega)
        intro b hb; rcases hb with rfl | rfl | rfl <;> exact in315_of_range_lo (by omega) (by omega)
      by_cases hk_317 : k ≤ 317
      · have hlo' : 295 * q2 ≤ k * q2 := Nat.mul_le_mul_right q2 (by omega)
        have hhi' : (k + 1) * q2 ≤ 318 * q2 := Nat.mul_le_mul_right q2 (by omega)
        refine covers_S0_shift_b0 hq1 hq2 h311 h613 h12 (b0 := 295) ?_ x (by omega) (by omega)
        intro b hb; rcases hb with rfl | rfl | rfl <;> exact in315_of_range_lo (by omega) (by omega)
      · by_cases hk_330 : k ≤ 330
        · have h1 : (k + 1) * q2 = k * q2 + q2 := by ring
          refine covers_S0_shift_b0 hq1 hq2 h311 h613 h12 (b0 := k) ?_ x (by omega) (by omega)
          intro b hb; rcases hb with rfl | rfl | rfl <;> exact in315_of_range_hi (by omega) (by omega)
        · have hlo' : 330 * q2 ≤ k * q2 := Nat.mul_le_mul_right q2 (by omega)
          refine covers_S0_shift_b0 hq1 hq2 h311 h613 h12 (b0 := 330) ?_ x (by omega) hhi
          intro b hb; rcases hb with rfl | rfl | rfl <;> exact in315_of_range_hi (by omega) (by omega)
  refine covers_of_complement hHalfCov ?_
  rw [S0_sum_eq hq1 hq2 h311 h12]
  omega

private def checkPdiv315R (start : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (315 % start != 0 || pdivs315List.elem start) && checkPdiv315R (start + 1) k

private lemma checkPdiv315R_sound :
    ∀ len start, checkPdiv315R start len = true →
      ∀ d, start ≤ d → d < start + len → d ∣ 315 → d ∈ pdivs315List
  | 0, _, _, _, h1, h2, _ => by omega
  | k + 1, start, h, d, h1, h2, hdvd => by
    simp only [checkPdiv315R, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
      List.elem_eq_mem, decide_eq_true_eq] at h
    by_cases hdeq : d = start
    · subst hdeq
      rcases h.1 with hmod | hmem
      · exact absurd (Nat.mod_eq_zero_of_dvd hdvd) hmod
      · exact hmem
    · exact checkPdiv315R_sound k (start + 1) h.2 d (by omega) (by omega) hdvd

private lemma pdivs315_eq_properDivisors : (315 : ℕ).properDivisors = pdivs315List.toFinset := by
  have hchk1 : checkPdiv315R 1 160 = true := by decide
  have hchk2 : checkPdiv315R 161 154 = true := by decide
  refine Finset.Subset.antisymm ?_ pdivs315List_sub
  intro d hd
  rcases Nat.mem_properDivisors.mp hd with ⟨hdvd, hlt⟩
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdvd (by norm_num)
  by_cases h1 : d < 161
  · exact List.mem_toFinset.mpr (checkPdiv315R_sound 160 1 hchk1 d hd_pos h1 hdvd)
  · exact List.mem_toFinset.mpr (checkPdiv315R_sound 154 161 hchk2 d (by omega) (by omega) hdvd)

private lemma covers_union_pdivs315_mul {S : Finset ℕ} {M L : ℕ}
    (hM : 0 < M)
    (hdisj : Disjoint S ((315 : ℕ).properDivisors.image (M * ·)))
    (hL2 : 2 * L ≤ ∑ i ∈ S, i)
    (hCov : Covers S L (∑ i ∈ S, i - L))
    (hstep : 2 * M + 2 * L ≤ ∑ i ∈ S, i + 1) :
    Covers (S ∪ (315 : ℕ).properDivisors.image (M * ·)) L
      (∑ i ∈ S ∪ (315 : ℕ).properDivisors.image (M * ·), i - L) := by
  have hlist_eq : ((315 : ℕ).properDivisors.image (M * ·)) = (pdivs315List.map (M * ·)).toFinset := by
    rw [pdivs315_eq_properDivisors]
    ext y
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_map]
  rw [hlist_eq]
  have hnd : (pdivs315List.map (M * ·)).Nodup :=
    pdivs315List_nodup.map (fun a b h => Nat.eq_of_mul_eq_mul_left hM h)
  have hdisj' : ∀ e ∈ pdivs315List.map (M * ·), e ∉ S := by
    intro e he heS
    rw [Finset.disjoint_left] at hdisj
    exact hdisj heS (hlist_eq.symm ▸ List.mem_toFinset.mpr he)
  refine covers_append_steps L (pdivs315List.map (M * ·)) S hnd hdisj' hL2 hCov ?_
  simp only [pdivs315List, List.map_cons, List.map_nil, checkSteps, Bool.and_true,
    Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

private lemma covers_315_q1_q2_q3 {q1 q2 q3 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (h311 : 311 ≤ q1) (h613 : q1 ≤ 613)
    (h12 : q1 < q2) (hq2_hi : q2 ≤ 788) (h23 : q2 < q3) (hq3_hi : q3 ≤ 1270) :
    Covers (315 * q1 * q2 * q3).properDivisors 11500 (Usum (315 * q1 * q2 * q3) - 11500) := by
  have hndvd_315 : ∀ {p : ℕ}, p.Prime → 311 ≤ p → ¬ p ∣ 315 := by
    intro p hp hp311 h
    have h315 : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315] at h
    rcases hp.dvd_mul.mp h with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hq1_315 := hndvd_315 hq1 h311
  have hq2_315 := hndvd_315 hq2 (by omega)
  have hq3_315 := hndvd_315 hq3 (by omega)
  have hsum_pdivs : ∀ M, 0 < M → ∑ i ∈ (315 : ℕ).properDivisors.image (M * ·), i = 309 * M := by
    intro M hM
    rw [Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hM h), ← Finset.mul_sum]
    change M * Usum 315 = 309 * M
    rw [Usum_315]; ring
  -- Layer-by-layer disjointness helper via (q1 | x, q2 | x, q3 | x) signature!
  have hsig_div : ∀ {x M : ℕ}, x ∈ (315 : ℕ).divisors.image (M * ·) → M ∣ x ∧
      (∀ p : ℕ, p.Prime → 311 ≤ p → ¬ p ∣ M → ¬ p ∣ x) := by
    intro x M hx
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    refine ⟨⟨d, rfl⟩, fun p hp hp311 hpM hpx => ?_⟩
    rcases hp.dvd_mul.mp hpx with h1 | h2
    · exact hpM h1
    · exact hndvd_315 hp hp311 (dvd_trans h2 (Nat.mem_divisors.mp hd).1)
  have hsig_pdiv : ∀ {x M : ℕ}, x ∈ (315 : ℕ).properDivisors.image (M * ·) → M ∣ x ∧
      (∀ p : ℕ, p.Prime → 311 ≤ p → ¬ p ∣ M → ¬ p ∣ x) := fun hx =>
    hsig_div (Finset.image_subset_image Nat.properDivisors_subset_divisors hx)
  have hndvd_p : ∀ {p q : ℕ}, p.Prime → q.Prime → p ≠ q → ¬ p ∣ q := by
    intro p q hp hq hne h
    rcases hq.eq_one_or_self_of_dvd p h with h1 | h2
    · exact hp.ne_one h1
    · exact hne h2
  have hndvd_mul : ∀ {p a b : ℕ}, p.Prime → ¬ p ∣ a → ¬ p ∣ b → ¬ p ∣ a * b := fun hp ha hb h =>
    (hp.dvd_mul.mp h).elim ha hb
  -- Start with S0 = divs315 U q1*divs315 U q2*divs315
  set S0 := S0Finset q1 q2
  have hCov0 := covers_S0_full hq1 hq2 h311 h613 h12 hq2_hi
  have hSum0 : ∑ i ∈ S0, i = 624 * (1 + q1 + q2) := S0_sum_eq hq1 hq2 h311 h12
  have hS0_nq3 : ∀ x ∈ S0, ¬ q3 ∣ x := by
    intro x hx
    simp only [S0, S0Finset, Finset.mem_union] at hx
    rcases hx with (h1 | h2) | h3
    · exact fun h => hq3_315 (dvd_trans h (Nat.mem_divisors.mp h1).1)
    · exact (hsig_div h2).2 q3 hq3 (by omega) (hndvd_p hq3 hq1 (by omega))
    · exact (hsig_div h3).2 q3 hq3 (by omega) (hndvd_p hq3 hq2 (by omega))
  -- S1 = S0 U q3*pdivs315
  set S1 := S0 ∪ (315 : ℕ).properDivisors.image (q3 * ·)
  have hdisj1 : Disjoint S0 ((315 : ℕ).properDivisors.image (q3 * ·)) := by
    rw [Finset.disjoint_left]; intro x hx0 hx1
    exact hS0_nq3 x hx0 (hsig_pdiv hx1).1
  have hCov1 := covers_union_pdivs315_mul hq3.pos hdisj1 (by omega) hCov0 (by omega)
  have hSum1 : ∑ i ∈ S1, i = 624 * (1 + q1 + q2) + 309 * q3 := by
    rw [Finset.sum_union hdisj1, hSum0, hsum_pdivs q3 hq3.pos]
  -- S2 = insert (315 * q3) S1
  set S2 := insert (315 * q3) S1
  have h315q3_not : 315 * q3 ∉ S1 := by
    intro h
    rw [Finset.mem_union] at h
    rcases h with h0 | h1
    · exact hS0_nq3 (315 * q3) h0 ⟨315, mul_comm 315 q3⟩
    · rcases Finset.mem_image.mp h1 with ⟨d, hd, heq⟩
      have hd315 : d = 315 := Nat.eq_of_mul_eq_mul_left hq3.pos (by linarith)
      exact (Nat.mem_properDivisors.mp hd).2.ne hd315
  have hCov2 := covers_insert_step hCov1 h315q3_not (by rw [hSum1]; omega) (by rw [hSum1]; omega)
  have hSum2 : ∑ i ∈ S2, i = 624 * (1 + q1 + q2 + q3) := by
    rw [Finset.sum_insert h315q3_not, hSum1]; ring
  have hS2_npair : ∀ x ∈ S2, ¬ (q1 ∣ x ∧ q2 ∣ x) ∧ ¬ (q1 ∣ x ∧ q3 ∣ x) ∧ ¬ (q2 ∣ x ∧ q3 ∣ x) := by
    intro x hx
    simp only [S2, S1, S0, S0Finset, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | (((h0 | h1) | h2) | h3)
    · refine ⟨fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_, fun ⟨h, _⟩ => ?_⟩
      · exact hndvd_mul hq1 hq1_315 (hndvd_p hq1 hq3 (by omega)) h
      · exact hndvd_mul hq1 hq1_315 (hndvd_p hq1 hq3 (by omega)) h
      · exact hndvd_mul hq2 hq2_315 (hndvd_p hq2 hq3 (by omega)) h
    · refine ⟨fun ⟨h, _⟩ => hq1_315 (dvd_trans h (Nat.mem_divisors.mp h0).1),
              fun ⟨h, _⟩ => hq1_315 (dvd_trans h (Nat.mem_divisors.mp h0).1),
              fun ⟨h, _⟩ => hq2_315 (dvd_trans h (Nat.mem_divisors.mp h0).1)⟩
    · refine ⟨fun ⟨_, h⟩ => (hsig_div h1).2 q2 hq2 (by omega) (hndvd_p hq2 hq1 (by omega)) h,
              fun ⟨_, h⟩ => (hsig_div h1).2 q3 hq3 (by omega) (hndvd_p hq3 hq1 (by omega)) h,
              fun ⟨h, _⟩ => (hsig_div h1).2 q2 hq2 (by omega) (hndvd_p hq2 hq1 (by omega)) h⟩
    · refine ⟨fun ⟨h, _⟩ => (hsig_div h2).2 q1 hq1 h311 (hndvd_p hq1 hq2 (by omega)) h,
              fun ⟨h, _⟩ => (hsig_div h2).2 q1 hq1 h311 (hndvd_p hq1 hq2 (by omega)) h,
              fun ⟨_, h⟩ => (hsig_div h2).2 q3 hq3 (by omega) (hndvd_p hq3 hq2 (by omega)) h⟩
    · refine ⟨fun ⟨h, _⟩ => (hsig_pdiv h3).2 q1 hq1 h311 (hndvd_p hq1 hq3 (by omega)) h,
              fun ⟨h, _⟩ => (hsig_pdiv h3).2 q1 hq1 h311 (hndvd_p hq1 hq3 (by omega)) h,
              fun ⟨h, _⟩ => (hsig_pdiv h3).2 q2 hq2 (by omega) (hndvd_p hq2 hq3 (by omega)) h⟩
  -- S3 = S2 U (q1*q2)*pdivs315
  set S3 := S2 ∪ (315 : ℕ).properDivisors.image ((q1 * q2) * ·)
  have hdisj3 : Disjoint S2 ((315 : ℕ).properDivisors.image ((q1 * q2) * ·)) := by
    rw [Finset.disjoint_left]; intro x hx2 hx3
    have h12d := (hsig_pdiv hx3).1
    exact (hS2_npair x hx2).1 ⟨dvd_trans (dvd_mul_right q1 q2) h12d, dvd_trans (dvd_mul_left q2 q1) h12d⟩
  have hstep3 : 2 * (q1 * q2) + 2 * 11500 ≤ ∑ i ∈ S2, i + 1 := by
    rw [hSum2]
    have h1 : 2 * (q1 * q2) ≤ 1226 * q2 := by
      have := Nat.mul_le_mul_right q2 (show 2 * q1 ≤ 1226 by omega)
      linarith
    have h2 : 1248 * q2 ≤ 624 * (q2 + q3) := by omega
    have h3 : 23000 ≤ 624 * q1 := by omega
    omega
  have hCov3 := covers_union_pdivs315_mul (Nat.mul_pos hq1.pos hq2.pos) hdisj3 (by rw [hSum2]; omega) hCov2 hstep3
  have hSum3 : ∑ i ∈ S3, i = 624 * (1 + q1 + q2 + q3) + 309 * (q1 * q2) := by
    rw [Finset.sum_union hdisj3, hSum2, hsum_pdivs _ (Nat.mul_pos hq1.pos hq2.pos)]
  -- S4 = S3 U (q1*q3)*pdivs315
  set S4 := S3 ∪ (315 : ℕ).properDivisors.image ((q1 * q3) * ·)
  have hdisj4 : Disjoint S3 ((315 : ℕ).properDivisors.image ((q1 * q3) * ·)) := by
    rw [Finset.disjoint_left]; intro x hx3 hx4
    have h13d := (hsig_pdiv hx4).1
    rw [Finset.mem_union] at hx3
    rcases hx3 with hx2 | hx12
    · exact (hS2_npair x hx2).2.1 ⟨dvd_trans (dvd_mul_right q1 q3) h13d, dvd_trans (dvd_mul_left q3 q1) h13d⟩
    · exact (hsig_pdiv hx12).2 q3 hq3 (by omega)
        (hndvd_mul hq3 (hndvd_p hq3 hq1 (by omega)) (hndvd_p hq3 hq2 (by omega)))
        (dvd_trans (dvd_mul_left q3 q1) h13d)
  have hstep4 : 2 * (q1 * q3) + 2 * 11500 ≤ ∑ i ∈ S3, i + 1 := by
    rw [hSum3]
    have h1 : 2 * (q1 * q3) ≤ 2540 * q1 := by
      have := Nat.mul_le_mul_left q1 (show 2 * q3 ≤ 2540 by omega)
      linarith
    have h2 : 309 * 312 * q1 ≤ 309 * (q1 * q2) := by
      have := Nat.mul_le_mul_left (309 * q1) (show 312 ≤ q2 by omega)
      linarith
    omega
  have hCov4 := covers_union_pdivs315_mul (Nat.mul_pos hq1.pos hq3.pos) hdisj4 (by rw [hSum3]; omega) hCov3 hstep4
  have hSum4 : ∑ i ∈ S4, i = 624 * (1 + q1 + q2 + q3) + 309 * (q1 * q2) + 309 * (q1 * q3) := by
    rw [Finset.sum_union hdisj4, hSum3, hsum_pdivs _ (Nat.mul_pos hq1.pos hq3.pos)]
  -- S5 = S4 U (q2*q3)*pdivs315
  set S5 := S4 ∪ (315 : ℕ).properDivisors.image ((q2 * q3) * ·)
  have hdisj5 : Disjoint S4 ((315 : ℕ).properDivisors.image ((q2 * q3) * ·)) := by
    rw [Finset.disjoint_left]; intro x hx4 hx5
    have h23d := (hsig_pdiv hx5).1
    simp only [S4, S3, Finset.mem_union] at hx4
    rcases hx4 with (hx2 | hx12) | hx13
    · exact (hS2_npair x hx2).2.2 ⟨dvd_trans (dvd_mul_right q2 q3) h23d, dvd_trans (dvd_mul_left q3 q2) h23d⟩
    · exact (hsig_pdiv hx12).2 q3 hq3 (by omega)
        (hndvd_mul hq3 (hndvd_p hq3 hq1 (by omega)) (hndvd_p hq3 hq2 (by omega)))
        (dvd_trans (dvd_mul_left q3 q2) h23d)
    · exact (hsig_pdiv hx13).2 q2 hq2 (by omega)
        (hndvd_mul hq2 (hndvd_p hq2 hq1 (by omega)) (hndvd_p hq2 hq3 (by omega)))
        (dvd_trans (dvd_mul_right q2 q3) h23d)
  have hstep5 : 2 * (q2 * q3) + 2 * 11500 ≤ ∑ i ∈ S4, i + 1 := by
    rw [hSum4]
    have h1 : 2 * (q2 * q3) ≤ 1576 * q3 := by
      have := Nat.mul_le_mul_right q3 (show 2 * q2 ≤ 1576 by omega)
      linarith
    have h2 : 309 * 311 * q3 ≤ 309 * (q1 * q3) := by
      have := Nat.mul_le_mul_right q3 (show 309 * 311 ≤ 309 * q1 by omega)
      linarith
    omega
  have hCov5 := covers_union_pdivs315_mul (Nat.mul_pos hq2.pos hq3.pos) hdisj5 (by rw [hSum4]; omega) hCov4 hstep5
  have hSum5 : ∑ i ∈ S5, i = 624 * (1 + q1 + q2 + q3) + 309 * (q1 * q2) + 309 * (q1 * q3) + 309 * (q2 * q3) := by
    rw [Finset.sum_union hdisj5, hSum4, hsum_pdivs _ (Nat.mul_pos hq2.pos hq3.pos)]
  -- Insert 315*q1*q2, 315*q1*q3, 315*q2*q3
  have hnot_315_12 : 315 * (q1 * q2) ∉ S5 := by
    intro h
    simp only [S5, S4, S3, Finset.mem_union] at h
    rcases h with ((hx2 | hx12) | hx13) | hx23
    · exact (hS2_npair _ hx2).1 ⟨⟨315 * q2, by ring⟩, ⟨315 * q1, by ring⟩⟩
    · rcases Finset.mem_image.mp hx12 with ⟨d, hd, heq⟩
      have hd315 : d = 315 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq1.pos hq2.pos) (by linarith)
      exact (Nat.mem_properDivisors.mp hd).2.ne hd315
    · exact hndvd_mul hq3 hq3_315 (hndvd_mul hq3 (hndvd_p hq3 hq1 (by omega)) (hndvd_p hq3 hq2 (by omega)))
        (dvd_trans (dvd_mul_left q3 q1) (hsig_pdiv hx13).1)
    · exact hndvd_mul hq3 hq3_315 (hndvd_mul hq3 (hndvd_p hq3 hq1 (by omega)) (hndvd_p hq3 hq2 (by omega)))
        (dvd_trans (dvd_mul_left q3 q2) (hsig_pdiv hx23).1)
  set S6 := insert (315 * (q1 * q2)) S5
  have hstep6 : 315 * (q1 * q2) + 2 * 11500 ≤ ∑ i ∈ S5, i + 1 := by
    rw [hSum5]
    have h1 : 6 * (q1 * q2) ≤ 6 * (q1 * q3) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left q1 (by omega))
    have h2 : 23000 ≤ 624 * q1 := by omega
    omega
  have hCov6 := covers_insert_step hCov5 hnot_315_12 (by rw [hSum5]; omega) hstep6
  have hSum6 : ∑ i ∈ S6, i = 624 * (1 + q1 + q2 + q3 + q1 * q2) + 309 * (q1 * q3) + 309 * (q2 * q3) := by
    rw [Finset.sum_insert hnot_315_12, hSum5]; ring
  have hnot_315_13 : 315 * (q1 * q3) ∉ S6 := by
    intro h
    simp only [S6, S5, S4, S3, Finset.mem_insert, Finset.mem_union] at h
    rcases h with heq | (((hx2 | hx12) | hx13) | hx23)
    · have : q1 * q3 = q1 * q2 := Nat.eq_of_mul_eq_mul_left (by norm_num) heq
      have : q3 = q2 := Nat.eq_of_mul_eq_mul_left hq1.pos this
      omega
    · exact (hS2_npair _ hx2).2.1 ⟨⟨315 * q3, by ring⟩, ⟨315 * q1, by ring⟩⟩
    · exact hndvd_mul hq2 hq2_315 (hndvd_mul hq2 (hndvd_p hq2 hq1 (by omega)) (hndvd_p hq2 hq3 (by omega)))
        (dvd_trans (dvd_mul_left q2 q1) (hsig_pdiv hx12).1)
    · rcases Finset.mem_image.mp hx13 with ⟨d, hd, heq⟩
      have hd315 : d = 315 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq1.pos hq3.pos) (by linarith)
      exact (Nat.mem_properDivisors.mp hd).2.ne hd315
    · exact hndvd_mul hq2 hq2_315 (hndvd_mul hq2 (hndvd_p hq2 hq1 (by omega)) (hndvd_p hq2 hq3 (by omega)))
        (dvd_trans (dvd_mul_right q2 q3) (hsig_pdiv hx23).1)
  set S7 := insert (315 * (q1 * q3)) S6
  have hstep7 : 315 * (q1 * q3) + 2 * 11500 ≤ ∑ i ∈ S6, i + 1 := by
    rw [hSum6]
    have h1 : 6 * (q1 * q3) ≤ 6 * (q2 * q3) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_right q3 (by omega))
    have h2 : 23000 ≤ 624 * q1 := by omega
    omega
  have hCov7 := covers_insert_step hCov6 hnot_315_13 (by rw [hSum6]; omega) hstep7
  have hSum7 : ∑ i ∈ S7, i = 624 * (1 + q1 + q2 + q3 + q1 * q2 + q1 * q3) + 309 * (q2 * q3) := by
    rw [Finset.sum_insert hnot_315_13, hSum6]; ring
  have hnot_315_23 : 315 * (q2 * q3) ∉ S7 := by
    intro h
    simp only [S7, S6, S5, S4, S3, Finset.mem_insert, Finset.mem_union] at h
    rcases h with heq1 | heq2 | (((hx2 | hx12) | hx13) | hx23)
    · have : q2 * q3 = q1 * q3 := Nat.eq_of_mul_eq_mul_left (by norm_num) heq1
      have : q2 = q1 := Nat.eq_of_mul_eq_mul_right hq3.pos this
      omega
    · have : q2 * q3 = q1 * q2 := Nat.eq_of_mul_eq_mul_left (by norm_num) heq2
      have : q3 = q1 := Nat.eq_of_mul_eq_mul_left hq2.pos (by linarith)
      omega
    · exact (hS2_npair _ hx2).2.2 ⟨⟨315 * q3, by ring⟩, ⟨315 * q2, by ring⟩⟩
    · exact hndvd_mul hq1 hq1_315 (hndvd_mul hq1 (hndvd_p hq1 hq2 (by omega)) (hndvd_p hq1 hq3 (by omega)))
        (dvd_trans (dvd_mul_right q1 q2) (hsig_pdiv hx12).1)
    · exact hndvd_mul hq1 hq1_315 (hndvd_mul hq1 (hndvd_p hq1 hq2 (by omega)) (hndvd_p hq1 hq3 (by omega)))
        (dvd_trans (dvd_mul_right q1 q3) (hsig_pdiv hx13).1)
    · rcases Finset.mem_image.mp hx23 with ⟨d, hd, heq⟩
      have hd315 : d = 315 := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hq2.pos hq3.pos) (by linarith)
      exact (Nat.mem_properDivisors.mp hd).2.ne hd315
  set S8 := insert (315 * (q2 * q3)) S7
  have hstep8 : 315 * (q2 * q3) + 2 * 11500 ≤ ∑ i ∈ S7, i + 1 := by
    rw [hSum7]
    have h1 : 6 * (q2 * q3) ≤ 624 * (q1 * q3) := by
      have : 6 * q2 ≤ 624 * q1 := by omega
      linarith [Nat.mul_le_mul_right q3 this]
    have h2 : 23000 ≤ 624 * q1 := by omega
    omega
  have hCov8 := covers_insert_step hCov7 hnot_315_23 (by rw [hSum7]; omega) hstep8
  have hSum8 : ∑ i ∈ S8, i = 624 * (1 + q1 + q2 + q3 + q1 * q2 + q1 * q3 + q2 * q3) := by
    rw [Finset.sum_insert hnot_315_23, hSum7]; ring
  -- S9 = S8 U (q1*q2*q3)*pdivs315
  set S9 := S8 ∪ (315 : ℕ).properDivisors.image ((q1 * q2 * q3) * ·)
  have hdisj9 : Disjoint S8 ((315 : ℕ).properDivisors.image ((q1 * q2 * q3) * ·)) := by
    rw [Finset.disjoint_left]; intro x hx8 hx9
    have hall := (hsig_pdiv hx9).1
    have hd1 : q1 ∣ x := dvd_trans ⟨q2 * q3, by ring⟩ hall
    have hd2 : q2 ∣ x := dvd_trans ⟨q1 * q3, by ring⟩ hall
    have hd3 : q3 ∣ x := dvd_trans ⟨q1 * q2, by ring⟩ hall
    simp only [S8, S7, S6, S5, S4, S3, Finset.mem_insert, Finset.mem_union] at hx8
    rcases hx8 with rfl | rfl | rfl | (((hx2 | hx12) | hx13) | hx23)
    · exact hndvd_mul hq1 hq1_315 (hndvd_mul hq1 (hndvd_p hq1 hq2 (by omega)) (hndvd_p hq1 hq3 (by omega))) hd1
    · exact hndvd_mul hq2 hq2_315 (hndvd_mul hq2 (hndvd_p hq2 hq1 (by omega)) (hndvd_p hq2 hq3 (by omega))) hd2
    · exact hndvd_mul hq3 hq3_315 (hndvd_mul hq3 (hndvd_p hq3 hq1 (by omega)) (hndvd_p hq3 hq2 (by omega))) hd3
    · exact (hS2_npair x hx2).1 ⟨hd1, hd2⟩
    · exact (hsig_pdiv hx12).2 q3 hq3 (by omega)
        (hndvd_mul hq3 (hndvd_p hq3 hq1 (by omega)) (hndvd_p hq3 hq2 (by omega))) hd3
    · exact (hsig_pdiv hx13).2 q2 hq2 (by omega)
        (hndvd_mul hq2 (hndvd_p hq2 hq1 (by omega)) (hndvd_p hq2 hq3 (by omega))) hd2
    · exact (hsig_pdiv hx23).2 q1 hq1 h311
        (hndvd_mul hq1 (hndvd_p hq1 hq2 (by omega)) (hndvd_p hq1 hq3 (by omega))) hd1
  have hstep9 : 2 * (q1 * q2 * q3) + 2 * 11500 ≤ ∑ i ∈ S8, i + 1 := by
    rw [hSum8]
    have ha : q1 * q2 * q3 ≤ 613 * (q2 * q3) := by
      have := Nat.mul_le_mul_right (q2 * q3) h613; linarith
    have hb : 1000760 * (q1 * q2 * q3) ≤ 1000760 * (624 * (q1 * q3) + 624 * (q1 * q2)) := by
      have h2 : q1 * q2 * q3 ≤ 788 * (q1 * q3) := by
        have := Nat.mul_le_mul_right (q1 * q3) hq2_hi; linarith
      have h3 : q1 * q2 * q3 ≤ 1270 * (q1 * q2) := by
        have := Nat.mul_le_mul_right (q1 * q2) hq3_hi; linarith
      have h4 : (624 * 1270) * (q1 * q2 * q3) ≤ 624 * 1270 * (788 * (q1 * q3)) :=
        Nat.mul_le_mul_left _ h2
      have h5 : (624 * 788) * (q1 * q2 * q3) ≤ 624 * 788 * (1270 * (q1 * q2)) :=
        Nat.mul_le_mul_left _ h3
      have h6 : 1000760 * (q1 * q2 * q3) ≤ (624 * 1270 + 624 * 788) * (q1 * q2 * q3) :=
        Nat.mul_le_mul_right _ (by norm_num)
      linarith
    have hb' : q1 * q2 * q3 ≤ 624 * (q1 * q3) + 624 * (q1 * q2) :=
      Nat.le_of_mul_le_mul_left hb (by norm_num)
    have hc : 23000 ≤ 11 * (q2 * q3) := by
      have : 312 * 313 ≤ q2 * q3 := Nat.mul_le_mul (by omega) (by omega)
      omega
    linarith
  have hCov9 := covers_union_pdivs315_mul (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)
    hdisj9 (by rw [hSum8]; omega) hCov8 hstep9
  have hSum9 : ∑ i ∈ S9, i = Usum (315 * q1 * q2 * q3) := by
    rw [Finset.sum_union hdisj9, hSum8, hsum_pdivs _ (Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos)]
    have hU := Usum_add_self (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (show 0 < 315 by norm_num) hq1.pos) hq2.pos) hq3.pos)
    have hcop1 : (315 : ℕ).Coprime q1 := (hq1.coprime_iff_not_dvd.mpr hq1_315).symm
    have hcop2 : (315 * q1).Coprime q2 :=
      (hq2.coprime_iff_not_dvd.mpr (hndvd_mul hq2 hq2_315 (hndvd_p hq2 hq1 (by omega)))).symm
    have hcop3 : (315 * q1 * q2).Coprime q3 :=
      (hq3.coprime_iff_not_dvd.mpr (hndvd_mul hq3 (hndvd_mul hq3 hq3_315 (hndvd_p hq3 hq1 (by omega)))
        (hndvd_p hq3 hq2 (by omega)))).symm
    have hs1 : sigma 1 q1 = q1 + 1 := by simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq1 1
    have hs2 : sigma 1 q2 = q2 + 1 := by simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq2 1
    have hs3 : sigma 1 q3 = q3 + 1 := by simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq3 1
    rw [sigma_mul_of_coprime hcop3, sigma_mul_of_coprime hcop2, sigma_mul_of_coprime hcop1,
        sigma_315, hs1, hs2, hs3] at hU
    linarith
  have hS9_sub : S9 ⊆ (315 * q1 * q2 * q3).properDivisors := by
    have hmul_lt : ∀ a b, a ∣ 315 → a ≤ 315 → b ∣ q1 * q2 * q3 → b < q1 * q2 * q3 →
        a * b ∈ (315 * q1 * q2 * q3).properDivisors := by
      intro a b ha hale hb hblt
      rw [Nat.mem_properDivisors]
      refine ⟨?_, ?_⟩
      · have h1 := mul_dvd_mul ha hb
        simpa [mul_assoc] using h1
      · calc a * b ≤ 315 * b := Nat.mul_le_mul_right b hale
          _ < 315 * (q1 * q2 * q3) := Nat.mul_lt_mul_of_pos_left hblt (by norm_num)
          _ = 315 * q1 * q2 * q3 := by ring
    have hlt_q23 : q2 * q3 < q1 * q2 * q3 := by
      have := lt_mul_of_one_lt_left (Nat.mul_pos hq2.pos hq3.pos) hq1.one_lt
      linarith
    have hlt_q13 : q1 * q3 < q1 * q2 * q3 := by
      have := lt_mul_of_one_lt_left (Nat.mul_pos hq1.pos hq3.pos) hq2.one_lt
      linarith
    have hlt_q12 : q1 * q2 < q1 * q2 * q3 := lt_mul_of_one_lt_right (Nat.mul_pos hq1.pos hq2.pos) hq3.one_lt
    have hlt_q1 : q1 < q1 * q2 * q3 := lt_trans (lt_mul_of_one_lt_right hq1.pos hq2.one_lt) hlt_q12
    have hlt_q2 : q2 < q1 * q2 * q3 := lt_trans (lt_mul_of_one_lt_left hq2.pos hq1.one_lt) hlt_q12
    have hlt_q3 : q3 < q1 * q2 * q3 := lt_trans (lt_mul_of_one_lt_left hq3.pos hq2.one_lt) hlt_q23
    have hlt_1 : 1 < q1 * q2 * q3 := lt_trans hq1.one_lt hlt_q1
    have hsub_img_div : ∀ {b : ℕ}, b ∣ q1 * q2 * q3 → b < q1 * q2 * q3 →
        (315 : ℕ).divisors.image (b * ·) ⊆ (315 * q1 * q2 * q3).properDivisors := by
      intro b hb hblt x hx
      rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
      have h' := Nat.mem_divisors.mp hd
      simpa [mul_comm] using hmul_lt d b h'.1 (Nat.le_of_dvd (by norm_num) h'.1) hb hblt
    have hsub_img_pdiv : ∀ {b : ℕ}, b ∣ q1 * q2 * q3 → b < q1 * q2 * q3 →
        (315 : ℕ).properDivisors.image (b * ·) ⊆ (315 * q1 * q2 * q3).properDivisors :=
      fun hb hblt => Finset.Subset.trans (Finset.image_subset_image Nat.properDivisors_subset_divisors)
        (hsub_img_div hb hblt)
    have hS0_sub : S0 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.union_subset (Finset.union_subset
        (fun x hx => by
          have h' := Nat.mem_divisors.mp hx
          simpa using hmul_lt x 1 h'.1 (Nat.le_of_dvd (by norm_num) h'.1) (one_dvd _) hlt_1)
        (hsub_img_div ⟨q2 * q3, by ring⟩ hlt_q1))
        (hsub_img_div ⟨q1 * q3, by ring⟩ hlt_q2)
    have hS1_sub : S1 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.union_subset hS0_sub (hsub_img_pdiv ⟨q1 * q2, by ring⟩ hlt_q3)
    have hS2_sub : S2 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.insert_subset (hmul_lt 315 q3 dvd_rfl le_rfl ⟨q1 * q2, by ring⟩ hlt_q3) hS1_sub
    have hS3_sub : S3 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.union_subset hS2_sub (hsub_img_pdiv ⟨q3, by ring⟩ hlt_q12)
    have hS4_sub : S4 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.union_subset hS3_sub (hsub_img_pdiv ⟨q2, by ring⟩ hlt_q13)
    have hS5_sub : S5 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.union_subset hS4_sub (hsub_img_pdiv ⟨q1, by ring⟩ hlt_q23)
    have hS6_sub : S6 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.insert_subset (hmul_lt 315 (q1 * q2) dvd_rfl le_rfl ⟨q3, by ring⟩ hlt_q12) hS5_sub
    have hS7_sub : S7 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.insert_subset (hmul_lt 315 (q1 * q3) dvd_rfl le_rfl ⟨q2, by ring⟩ hlt_q13) hS6_sub
    have hS8_sub : S8 ⊆ (315 * q1 * q2 * q3).properDivisors :=
      Finset.insert_subset (hmul_lt 315 (q2 * q3) dvd_rfl le_rfl ⟨q1, by ring⟩ hlt_q23) hS7_sub
    refine Finset.union_subset hS8_sub (fun x hx => ?_)
    rcases Finset.mem_image.mp hx with ⟨d, hd, rfl⟩
    have h' := Nat.mem_properDivisors.mp hd
    rw [Nat.mem_properDivisors]
    refine ⟨?_, ?_⟩
    · rcases h'.1 with ⟨k, hk⟩
      exact ⟨k, by rw [hk]; ring⟩
    · have hpos : 0 < q1 * q2 * q3 := Nat.mul_pos (Nat.mul_pos hq1.pos hq2.pos) hq3.pos
      have hlt := Nat.mul_lt_mul_of_pos_left h'.2 hpos
      linarith
  have hCov9' : Covers S9 11500 (∑ i ∈ S9, i - 11500) := hCov9
  rw [hSum9] at hCov9'
  clear_value S0 S1 S2 S3 S4 S5 S6 S7 S8 S9
  exact covers_mono hS9_sub hCov9'

private lemma covers_mul_S0_pow {d q qa qb : ℕ} (k : ℕ)
    (hd : 0 < d) (h315 : 315 ∣ d) (hU : 9000000000 ≤ Usum d)
    (hq : q.Prime) (hq_lo : 311 ≤ q) (hq_hi : q ≤ 1270)
    (hqa : qa.Prime) (hqb : qb.Prime) (hqa_lo : 311 ≤ qa) (hqa_hi : qa ≤ 613)
    (hlt : qa < qb) (hqb_hi : qb ≤ 1270)
    (hne_a : q ≠ qa) (hne_b : q ≠ qb)
    (hqa_dvd : 315 * qa ∣ d) (hqb_dvd : 315 * qb ∣ d)
    (hCov : Covers d.properDivisors 11500 (Usum d - 11500)) :
    Covers (d * q ^ k).properDivisors 11500 (Usum (d * q ^ k) - 11500) := by
  have hS0_cov : Covers (S0Finset qa qb) 17000 95476 := by
    have hpig := covers_S0_pigeon hqa hqb hqa_lo hqa_hi hlt
    have hhi_le : hiChk qa qb ≤ 17000 := by
      simp only [hiChk]; split_ifs <;> omega
    have htop : 95476 ≤ 307 * qa - 1 := by omega
    exact fun x h1 h2 => hpig x (by omega) (by omega)
  have hndvd_315 : ¬ q ∣ 315 := by
    intro h
    have h315' : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315'] at h
    rcases hq.dvd_mul.mp h with h1 | h7
    · rcases hq.dvd_mul.mp h1 with h2 | h5
      · rcases hq.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hS0_ndvd : ∀ s ∈ S0Finset qa qb, ¬ q ∣ s := by
    intro s hs hqs
    simp only [S0Finset, Finset.mem_union] at hs
    rcases hs with (h0 | h1) | h2
    · exact hndvd_315 (dvd_trans hqs (Nat.mem_divisors.mp h0).1)
    · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
      rcases hq.dvd_mul.mp hqs with h | h
      · rcases hqa.eq_one_or_self_of_dvd q h with h1 | h2
        · exact hq.ne_one h1
        · exact hne_a h2
      · exact hndvd_315 (dvd_trans h (Nat.mem_divisors.mp hy).1)
    · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
      rcases hq.dvd_mul.mp hqs with h | h
      · rcases hqb.eq_one_or_self_of_dvd q h with h1 | h2
        · exact hq.ne_one h1
        · exact hne_b h2
      · exact hndvd_315 (dvd_trans h (Nat.mem_divisors.mp hy).1)
  induction k with
  | zero => simpa using hCov
  | succ m ih =>
    rw [pow_succ, ← mul_assoc]
    have hdm_pos : 0 < d * q ^ m := Nat.mul_pos hd (Nat.pow_pos hq.pos)
    have hUdm : 9000000000 ≤ Usum (d * q ^ m) :=
      le_trans hU (Usum_mono_dvd hdm_pos (dvd_mul_right d _))
    refine covers_mul_step_315 hdm_pos (dvd_mul_of_dvd_left h315 _) (by omega)
      hq (by omega) ih ?_ hS0_ndvd hS0_cov (by omega) (by omega) (by omega)
    intro s hs
    have hdmq_pos : 0 < d * q ^ m * q := Nat.mul_pos hdm_pos hq.pos
    have hsd : s ∣ d := by
      simp only [S0Finset, Finset.mem_union] at hs
      rcases hs with (h0 | h1) | h2
      · exact dvd_trans (Nat.mem_divisors.mp h0).1 h315
      · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
        exact dvd_trans (mul_comm qa y ▸ mul_dvd_mul_right (Nat.mem_divisors.mp hy).1 qa) hqa_dvd
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
        exact dvd_trans (mul_comm qb y ▸ mul_dvd_mul_right (Nat.mem_divisors.mp hy).1 qb) hqb_dvd
    have hs_le : s ≤ d := Nat.le_of_dvd hd hsd
    have h1 : 1 < q ^ m * q := by
      have : 1 ≤ q ^ m := Nat.one_le_pow _ _ hq.pos
      nlinarith
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hsd _) q, by nlinarith⟩

private lemma delta_narrow_311_613 {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hn_lt : n < 10 ^ 21) (hab : n.Abundant) (hnotpp : ¬ n.Pseudoperfect)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h311 : 311 ≤ q1) (h613 : q1 ≤ 613)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)
    (hmod12 : (sigma 1 n - 2 * n) % 12 = 6) :
    630 ≤ sigma 1 n - 2 * n ∧ sigma 1 n - 2 * n < hiChk q1 q2 ∧ q2 ≤ 788 ∧ q3 ≤ 1270 := by
  have hq2_hi := abundancy_q2_le_788 hab hq1 hq2 hq3 hq4 hq5 hq6 h311 h12 h23 h34 h45 h56 hn_eq hsig_eq
  have hq3_hi := abundancy_q3_le_1270 hab hq1 hq2 hq3 hq4 hq5 hq6 h311 h12 h23 h34 h45 h56 hn_eq hsig_eq
  have hq1_le : q1 ≤ q1 ^ a1 := pow_ge_base ha1
  have hq2_le : q2 ≤ q2 ^ a2 := pow_ge_base ha2
  have hq3_le : q3 ≤ q3 ^ a3 := pow_ge_base ha3
  have hq4_le : q4 ≤ q4 ^ a4 := pow_ge_base ha4
  have hq5_le : q5 ≤ q5 ^ a5 := pow_ge_base ha5
  have hq6_le : q6 ≤ q6 ^ a6 := pow_ge_base ha6
  have hq2_lo : 313 ≤ q2 := prime_ge_of_comp 312 hq2 (by norm_num) (by omega) (by decide)
  have hq3_lo : 317 ≤ q3 := prime_ge_of_comp 314 hq3 (by norm_num) (by omega) (by decide)
  have hq4_lo : 331 ≤ q4 := prime_ge_of_comp 318 hq4 (by norm_num) (by omega) (by decide)
  have hq5_lo : 337 ≤ q5 := prime_ge_of_comp 332 hq5 (by norm_num) (by omega) (by decide)
  have hprod_le : 315 * q1 * q2 * q3 * q4 * q5 * q6 < 10 ^ 21 := by
    have hle : 315 * q1 * q2 * q3 * q4 * q5 * q6 ≤ n := by
      rw [hn_eq]; exact mul7_le le_rfl hq1_le hq2_le hq3_le hq4_le hq5_le hq6_le
    omega
  have hq4_hi : q4 < 4700 := by
    by_contra hge; push Not at hge
    have := mul7_le (le_refl 315) h311 hq2_lo hq3_lo hge (by omega : 4700 ≤ q5) (by omega : 4700 ≤ q6)
    omega
  have hq5_hi : q5 < 17700 := by
    by_contra hge; push Not at hge
    have := mul7_le (le_refl 315) h311 hq2_lo hq3_lo hq4_lo hge (by omega : 17700 ≤ q6)
    omega
  -- Step A: Covers (315 * q1 * q2 * q3) on [11500, U - 11500]
  set b0 := 315 * q1 * q2 * q3
  have hb0_pos : 0 < b0 := by positivity
  have h315_b0 : 315 ∣ b0 := ⟨q1 * q2 * q3, by simp only [b0]; ring⟩
  have hUb0_ge : 9000000000 ≤ Usum b0 := by
    have hb0_ge : 315 * 311 * 313 * 317 ≤ b0 := mul4_le le_rfl h311 hq2_lo hq3_lo
    have h1 := Usum_ge_103_105_of_315_dvd hb0_pos h315_b0
    omega
  have hCov_b0 := covers_315_q1_q2_q3 hq1 hq2 hq3 h311 h613 h12 hq2_hi h23 hq3_hi
  -- Step B: Extend by q1^(a1-1), q2^(a2-1), q3^(a3-1)
  set b1 := b0 * q1 ^ (a1 - 1)
  have hCov_b1 : Covers b1.properDivisors 11500 (Usum b1 - 11500) := by
    by_cases ha1_1 : a1 = 1
    · have hb1_eq : b1 = b0 := by simp only [b1, ha1_1, Nat.sub_self, pow_zero, mul_one]
      rw [hb1_eq]; exact hCov_b0
    · have hq2_le504 : q2 ≤ 504 := by
        by_contra hgt; push Not at hgt
        have hsq : 311 ^ 2 ≤ q1 ^ a1 := by
          calc 311 ^ 2 ≤ q1 ^ 2 := Nat.pow_le_pow_left h311 2
            _ ≤ q1 ^ a1 := Nat.pow_le_pow_right hq1.pos (by omega)
        have : 315 * 311 ^ 2 * 505 * 505 * 505 * 505 * 505 ≤ n := by
          rw [hn_eq]; exact mul7_le le_rfl hsq (by omega) (by omega) (by omega) (by omega) (by omega)
        omega
      exact covers_mul_S0_pow (a1 - 1) hb0_pos h315_b0 hUb0_ge
        hq1 h311 (by omega) hq2 hq3 (by omega) (by omega) h23 hq3_hi (by omega) (by omega)
        ⟨q1 * q3, by simp only [b0]; ring⟩ ⟨q1 * q2, by simp only [b0]; ring⟩ hCov_b0
  have hb1_pos : 0 < b1 := Nat.mul_pos hb0_pos (Nat.pow_pos hq1.pos)
  have h315_b1 : 315 ∣ b1 := dvd_mul_of_dvd_left h315_b0 _
  have hUb1_ge : 9000000000 ≤ Usum b1 := le_trans hUb0_ge (Usum_mono_dvd hb1_pos (dvd_mul_right b0 _))
  set b2 := b1 * q2 ^ (a2 - 1)
  have hCov_b2 : Covers b2.properDivisors 11500 (Usum b2 - 11500) :=
    covers_mul_S0_pow (a2 - 1) hb1_pos h315_b1 hUb1_ge
      hq2 (by omega) (by omega) hq1 hq3 h311 h613 (by omega) hq3_hi (by omega) (by omega)
      (dvd_mul_of_dvd_left ⟨q2 * q3, by simp only [b0]; ring⟩ _)
      (dvd_mul_of_dvd_left ⟨q1 * q2, by simp only [b0]; ring⟩ _) hCov_b1
  have hb2_pos : 0 < b2 := Nat.mul_pos hb1_pos (Nat.pow_pos hq2.pos)
  have h315_b2 : 315 ∣ b2 := dvd_mul_of_dvd_left h315_b1 _
  have hUb2_ge : 9000000000 ≤ Usum b2 := le_trans hUb1_ge (Usum_mono_dvd hb2_pos (dvd_mul_right b1 _))
  set b3 := b2 * q3 ^ (a3 - 1)
  have hCov_b3 : Covers b3.properDivisors 11500 (Usum b3 - 11500) :=
    covers_mul_S0_pow (a3 - 1) hb2_pos h315_b2 hUb2_ge
      hq3 (by omega) hq3_hi hq1 hq2 h311 h613 h12 (by omega) (by omega) (by omega)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨q2 * q3, by simp only [b0]; ring⟩ _) _)
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨q1 * q3, by simp only [b0]; ring⟩ _) _) hCov_b2
  have hb3_eq : b3 = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := by
    simp only [b3, b2, b1, b0]
    have e1 : q1 * q1 ^ (a1 - 1) = q1 ^ a1 := by
      rw [← pow_succ']; congr 1; omega
    have e2 : q2 * q2 ^ (a2 - 1) = q2 ^ a2 := by
      rw [← pow_succ']; congr 1; omega
    have e3 : q3 * q3 ^ (a3 - 1) = q3 ^ a3 := by
      rw [← pow_succ']; congr 1; omega
    calc 315 * q1 * q2 * q3 * q1 ^ (a1 - 1) * q2 ^ (a2 - 1) * q3 ^ (a3 - 1)
        = 315 * (q1 * q1 ^ (a1 - 1)) * (q2 * q2 ^ (a2 - 1)) * (q3 * q3 ^ (a3 - 1)) := by ring
      _ = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 := by rw [e1, e2, e3]
  have hb3_pos : 0 < b3 := Nat.mul_pos hb2_pos (Nat.pow_pos hq3.pos)
  have h315_b3 : 315 ∣ b3 := dvd_mul_of_dvd_left h315_b2 _
  have hUb3_ge : 9000000000 ≤ Usum b3 := le_trans hUb2_ge (Usum_mono_dvd hb3_pos (dvd_mul_right b2 _))
  -- Step C: Extend by q4^a4, q5^a5
  have hndvd_315 : ∀ {p : ℕ}, p.Prime → 311 ≤ p → ¬ p ∣ 315 := by
    intro p hp hp311 h
    have h315' : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315'] at h
    rcases hp.dvd_mul.mp h with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hndvd_pow : ∀ {p q a : ℕ}, p.Prime → q.Prime → q < p → ¬ p ∣ q ^ a := by
    intro p q a hp hq hlt h
    have := Nat.le_of_dvd hq.pos (hp.dvd_of_dvd_pow h); omega
  have hndvd4 : ¬ q4 ∣ b3 := by
    rw [hb3_eq]; intro h
    rcases hq4.dvd_mul.mp h with h1 | h2
    · rcases hq4.dvd_mul.mp h1 with h1a | h1b
      · rcases hq4.dvd_mul.mp h1a with h1aa | h1ab
        · exact hndvd_315 hq4 (by omega) h1aa
        · exact hndvd_pow hq4 hq1 (by omega) h1ab
      · exact hndvd_pow hq4 hq2 (by omega) h1b
    · exact hndvd_pow hq4 hq3 h34 h2
  set d4 := b3 * q4 ^ a4
  have hCov4 : Covers d4.properDivisors 11500 (Usum d4 - 11500) :=
    covers_mul_prime_pow_315 a4 hb3_pos h315_b3 (by omega) hq4 (by omega)
      (by omega) (by omega) hndvd4 hCov_b3
  have hd4_pos : 0 < d4 := Nat.mul_pos hb3_pos (Nat.pow_pos hq4.pos)
  have hUd4_ge : 9000000000 ≤ Usum d4 := le_trans hUb3_ge (Usum_mono_dvd hd4_pos (dvd_mul_right b3 _))
  have hndvd5 : ¬ q5 ∣ d4 := by
    intro h
    rcases hq5.dvd_mul.mp h with h1 | h2
    · rw [hb3_eq] at h1
      rcases hq5.dvd_mul.mp h1 with h1a | h1b
      · rcases hq5.dvd_mul.mp h1a with h1aa | h1ab
        · rcases hq5.dvd_mul.mp h1aa with h1aaa | h1aab
          · exact hndvd_315 hq5 (by omega) h1aaa
          · exact hndvd_pow hq5 hq1 (by omega) h1aab
        · exact hndvd_pow hq5 hq2 (by omega) h1ab
      · exact hndvd_pow hq5 hq3 (by omega) h1b
    · exact hndvd_pow hq5 hq4 h45 h2
  set d5 := d4 * q5 ^ a5
  have hCov5 : Covers d5.properDivisors 11500 (Usum d5 - 11500) :=
    covers_mul_prime_pow_315 a5 hd4_pos (dvd_mul_of_dvd_left h315_b3 _) (by omega) hq5 (by omega)
      (by omega) (by omega) hndvd5 hCov4
  have hd5_eq : d5 = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
    simp only [d5, d4, hb3_eq]
  have hd5_pos : 0 < d5 := Nat.mul_pos hd4_pos (Nat.pow_pos hq5.pos)
  have hd5_ge : 1000000000000000 ≤ d5 := by
    have : 315 * 311 * 313 * 317 * 331 * 337 ≤ 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 :=
      mul6_le le_rfl (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [hd5_eq]; exact le_trans (by norm_num) this
  have hndvd6 : ¬ q6 ∣ d5 := by
    rw [hd5_eq]; intro h
    rcases hq6.dvd_mul.mp h with h1 | h2
    · rcases hq6.dvd_mul.mp h1 with h1a | h1b
      · rcases hq6.dvd_mul.mp h1a with h1aa | h1ab
        · rcases hq6.dvd_mul.mp h1aa with h1aaa | h1aab
          · rcases hq6.dvd_mul.mp h1aaa with h1aaaa | h1aaab
            · exact hndvd_315 hq6 (by omega) h1aaaa
            · exact hndvd_pow hq6 hq1 (by omega) h1aaab
          · exact hndvd_pow hq6 hq2 (by omega) h1aab
        · exact hndvd_pow hq6 hq3 (by omega) h1ab
      · exact hndvd_pow hq6 hq4 (by omega) h1b
    · exact hndvd_pow hq6 hq5 h56 h2
  have hd5_div3 : d5 / 3 = 105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 := by
    have hmul : d5 = 3 * (105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5) := by
      rw [hd5_eq]; ring
    rw [hmul, Nat.mul_div_right _ (by norm_num)]
  have hRat5 : Ratio6Divs (d5 / 3) := by
    rw [hd5_div3]
    have r1 : Ratio6Divs (105 * q1 ^ a1) := Ratio6Divs_105.mul_pow (by omega) (by omega) a1
    have r2 : Ratio6Divs (105 * q1 ^ a1 * q2 ^ a2) := r1.mul_pow (by omega) (by
      have := Nat.mul_le_mul_left 105 (show 311 ≤ q1 ^ a1 by omega); omega) a2
    have r3 : Ratio6Divs (105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3) := r2.mul_pow (by omega) (by
      have := mul3_le (le_refl 105) (show 311 ≤ q1 ^ a1 by omega) (show 313 ≤ q2 ^ a2 by omega); omega) a3
    have r4 : Ratio6Divs (105 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4) := r3.mul_pow (by omega) (by
      have := mul4_le (le_refl 105) (show 311 ≤ q1 ^ a1 by omega) (show 313 ≤ q2 ^ a2 by omega)
        (show 317 ≤ q3 ^ a3 by omega); omega) a4
    exact r4.mul_pow (by omega) (by
      have := mul5_le (le_refl 105) (show 311 ≤ q1 ^ a1 by omega) (show 313 ≤ q2 ^ a2 by omega)
        (show 317 ≤ q3 ^ a3 by omega) (show 331 ≤ q4 ^ a4 by omega); omega) a5
  have h2q6 : 2 * q6 ≤ d5 := by
    have h1 : d5 * q6 ≤ n := by rw [hn_eq, hd5_eq]; exact Nat.mul_le_mul_left _ hq6_le
    have h3 : 2 * 10 ^ 21 ≤ d5 * d5 := by
      have : 1000000000000000 * 1000000000000000 ≤ d5 * d5 := Nat.mul_le_mul hd5_ge hd5_ge
      omega
    have h4 : d5 * (2 * q6) ≤ d5 * d5 := by linarith
    exact Nat.le_of_mul_le_mul_left h4 hd5_pos
  have hn_d5 : n = d5 * q6 ^ a6 := by rw [hn_eq, hd5_eq]
  have hδ_lt11500 : sigma 1 n - 2 * n < 11500 := by
    have h := delta_lt_L_of_weird_ratio6 hd5_pos (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h315_b3 _) _)
      (le_trans (by norm_num) hd5_ge) hCov5 hRat5 hq6 (by omega) h2q6 hndvd6 ha6
      (hn_d5 ▸ hab) (hn_d5 ▸ hnotpp) (hn_d5 ▸ hdef)
    rwa [← hn_d5] at h
  have hn_pos : 0 < n := by rw [hn_d5]; exact Nat.mul_pos hd5_pos (Nat.pow_pos hq6.pos)
  -- S0Finset q1 q2 ⊆ n.properDivisors
  have hS0_sub : S0Finset q1 q2 ⊆ n.properDivisors := by
    have h315_12_dvd : 315 * q1 * q2 ∣ n := by
      rw [hn_eq]
      have h1 : 315 * q1 * q2 ∣ 315 * q1 ^ a1 * q2 ^ a2 := by
        have := mul_dvd_mul (mul_dvd_mul_left 315 (dvd_pow_self q1 (n := a1) (by omega)))
          (dvd_pow_self q2 (n := a2) (by omega))
        simpa [mul_assoc] using this
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h1 _) _) _) _
    have h315_12_lt : 315 * q1 * q2 < n := by
      have hle : 315 * q1 * q2 * q3 ≤ n := by
        rw [hn_eq]
        have : 315 * q1 * q2 * q3 * 1 * 1 * 1 ≤ 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 :=
          mul7_le le_rfl hq1_le hq2_le hq3_le (Nat.one_le_pow _ _ hq4.pos)
            (Nat.one_le_pow _ _ hq5.pos) (Nat.one_le_pow _ _ hq6.pos)
        linarith
      exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) hq3.one_lt) hle
    intro x hx
    simp only [S0Finset, Finset.mem_union] at hx
    have hxd : x ∣ 315 * q1 * q2 := by
      rcases hx with (h0 | h1) | h2
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mem_divisors.mp h0).1 q1) q2
      · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
        exact dvd_mul_of_dvd_left (mul_comm q1 y ▸ mul_dvd_mul_right (Nat.mem_divisors.mp hy).1 q1) q2
      · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
        have := mul_dvd_mul_right (Nat.mem_divisors.mp hy).1 q2
        have h1 : q2 * y ∣ 315 * q2 := by simpa [mul_comm] using this
        exact dvd_trans h1 ⟨q1, by ring⟩
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxd h315_12_dvd,
      lt_of_le_of_lt (Nat.le_of_dvd (by positivity) hxd) h315_12_lt⟩
  -- δ >= 630 (since δ % 12 = 6 and every x in [0, 624] with x % 12 = 6 is in in315!)
  have hδ_ge630 : 630 ≤ sigma 1 n - 2 * n := by
    by_contra hlt; push Not at hlt
    have hin : in315 (sigma 1 n - 2 * n) = true := by
      simp only [in315, Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, decide_eq_true_eq,
        Bool.and_eq_false_iff, decide_eq_false_iff_not]
      refine ⟨⟨⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩, by omega⟩, ?_⟩
      by_cases h : sigma 1 n - 2 * n < 310
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    rcases in315_sound hin with ⟨T, hT, hTsum⟩
    have hTsub : T ⊆ n.properDivisors :=
      Finset.Subset.trans hT (Finset.Subset.trans
        (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hS0_sub)
    exact hnotpp (pseudoperfect_of_sum_eq_delta hn_pos hab hTsub hTsum)
  -- δ < hiChk q1 q2 (since covers_S0_pigeon covers [hiChk q1 q2, 307*q1 - 1] ⊇ [hiChk, 11500])
  have hδ_lt_hi : sigma 1 n - 2 * n < hiChk q1 q2 := by
    by_contra hge; push Not at hge
    have htop : sigma 1 n - 2 * n ≤ 307 * q1 - 1 := by omega
    rcases covers_S0_pigeon hq1 hq2 h311 h613 h12 (sigma 1 n - 2 * n) hge htop with ⟨T, hT, hTsum⟩
    exact hnotpp (pseudoperfect_of_sum_eq_delta hn_pos hab (Finset.Subset.trans hT hS0_sub) hTsum)
  exact ⟨hδ_ge630, hδ_lt_hi, hq2_hi, hq3_hi⟩

/- ### Part 7: Certified Bitmask-Free Branch-and-Bound Verifier (`311 ≤ q₁ ≤ 613`) -/

private def primesQ1 : List ℕ := [311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809, 811, 821, 823, 827, 829, 839, 853, 857, 859, 863]
private def primesQ2 : List ℕ := [877, 881, 883, 887, 907, 911, 919, 929, 937, 941, 947, 953, 967, 971, 977, 983, 991, 997, 1009, 1013, 1019, 1021, 1031, 1033, 1039, 1049, 1051, 1061, 1063, 1069, 1087, 1091, 1093, 1097, 1103, 1109, 1117, 1123, 1129, 1151, 1153, 1163, 1171, 1181, 1187, 1193, 1201, 1213, 1217, 1223, 1229, 1231, 1237, 1249, 1259, 1277, 1279, 1283, 1289, 1291, 1297, 1301, 1303, 1307, 1319, 1321, 1327, 1361, 1367, 1373, 1381, 1399, 1409, 1423, 1427, 1429, 1433, 1439, 1447, 1451, 1453, 1459, 1471, 1481, 1483, 1487, 1489]
private def primesQ3 : List ℕ := [1493, 1499, 1511, 1523, 1531, 1543, 1549, 1553, 1559, 1567, 1571, 1579, 1583, 1597, 1601, 1607, 1609, 1613, 1619, 1621, 1627, 1637, 1657, 1663, 1667, 1669, 1693, 1697, 1699, 1709, 1721, 1723, 1733, 1741, 1747, 1753, 1759, 1777, 1783, 1787, 1789, 1801, 1811, 1823, 1831, 1847, 1861, 1867, 1871, 1873, 1877, 1879, 1889, 1901, 1907, 1913, 1931, 1933, 1949, 1951, 1973, 1979, 1987, 1993, 1997, 1999, 2003, 2011, 2017, 2027, 2029, 2039, 2053, 2063, 2069, 2081, 2083, 2087, 2089, 2099, 2111, 2113, 2129, 2131, 2137, 2141]
private def primesQ4 : List ℕ := [2143, 2153, 2161, 2179, 2203, 2207, 2213, 2221, 2237, 2239, 2243, 2251, 2267, 2269, 2273, 2281, 2287, 2293, 2297, 2309, 2311, 2333, 2339, 2341, 2347, 2351, 2357, 2371, 2377, 2381, 2383, 2389, 2393, 2399, 2411, 2417, 2423, 2437, 2441, 2447, 2459, 2467, 2473, 2477, 2503, 2521, 2531, 2539, 2543, 2549, 2551, 2557, 2579, 2591, 2593, 2609, 2617, 2621, 2633, 2647, 2657, 2659, 2663, 2671, 2677, 2683, 2687, 2689, 2693, 2699, 2707, 2711, 2713, 2719, 2729, 2731, 2741, 2749, 2753, 2767, 2777, 2789, 2791, 2797, 2801, 2803]

private def primesList : List ℕ := primesQ1 ++ primesQ2 ++ primesQ3 ++ primesQ4

private def isSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isSorted (b :: rest)

private lemma pairwise_of_isSorted : ∀ l : List ℕ, isSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: rest, h => by
    simp only [isSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have hih := pairwise_of_isSorted (b :: rest) h.2
    rw [List.pairwise_cons] at hih ⊢
    refine ⟨fun x hx => ?_, List.pairwise_cons.mpr hih⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact h.1
    · exact lt_trans h.1 (hih.1 x hx')

private lemma primesList_sorted : primesList.Pairwise (· < ·) := by
  have h1 : primesQ1.Pairwise (· < ·) := pairwise_of_isSorted _ (by decide)
  have h2 : primesQ2.Pairwise (· < ·) := pairwise_of_isSorted _ (by decide)
  have h3 : primesQ3.Pairwise (· < ·) := pairwise_of_isSorted _ (by decide)
  have h4 : primesQ4.Pairwise (· < ·) := pairwise_of_isSorted _ (by decide)
  have hb12 : ∀ a ∈ primesQ1, a < 877 := by decide
  have hb2a : ∀ b ∈ primesQ2, 877 ≤ b := by decide
  have hb2b : ∀ a ∈ primesQ2, a < 1493 := by decide
  have hb3a : ∀ b ∈ primesQ3, 1493 ≤ b := by decide
  have hb3b : ∀ a ∈ primesQ3, a < 2143 := by decide
  have hb4a : ∀ b ∈ primesQ4, 2143 ≤ b := by decide
  have h12 : (primesQ1 ++ primesQ2).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨h1, h2, fun a ha b hb => lt_of_lt_of_le (hb12 a ha) (hb2a b hb)⟩
  have h123 : (primesQ1 ++ primesQ2 ++ primesQ3).Pairwise (· < ·) :=
    List.pairwise_append.mpr ⟨h12, h3, fun a ha b hb => by
      rw [List.mem_append] at ha
      rcases ha with ha1 | ha2
      · exact lt_trans (hb12 a ha1) (lt_of_lt_of_le (by norm_num) (hb3a b hb))
      · exact lt_of_lt_of_le (hb2b a ha2) (hb3a b hb)⟩
  exact List.pairwise_append.mpr ⟨h123, h4, fun a ha b hb => by
    rw [List.mem_append, List.mem_append] at ha
    rcases ha with (ha1 | ha2) | ha3
    · exact lt_trans (hb12 a ha1) (lt_of_lt_of_le (by norm_num) (hb4a b hb))
    · exact lt_trans (hb2b a ha2) (lt_of_lt_of_le (by norm_num) (hb4a b hb))
    · exact lt_of_lt_of_le (hb3b a ha3) (hb4a b hb)⟩



private def hasSmallOddDiv (n : ℕ) : Bool :=
  (n % 3 == 0) || (n % 5 == 0) || (n % 7 == 0) || (n % 11 == 0) ||
  (n % 13 == 0) || (n % 17 == 0) || (n % 19 == 0) || (n % 23 == 0) ||
  (n % 29 == 0) || (n % 31 == 0) || (n % 37 == 0) || (n % 41 == 0) ||
  (n % 43 == 0) || (n % 47 == 0) || (n % 53 == 0)

private lemma not_prime_of_hasSmallOddDiv {n : ℕ} (h54 : 54 ≤ n) (h : hasSmallOddDiv n = true) :
    ¬ n.Prime := by
  intro hp
  simp only [hasSmallOddDiv, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) <;>
    (have hdvd := Nat.dvd_of_mod_eq_zero h
     rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | h2 <;> omega)

private def checkOddIn (ps : List ℕ) (cur : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (hasSmallOddDiv cur || ps.elem cur) && checkOddIn ps (cur + 2) k

private lemma checkOddIn_sound (ps : List ℕ) :
    ∀ k cur, checkOddIn ps cur k = true →
      ∀ p, p.Prime → 54 ≤ p → cur ≤ p → p < cur + 2 * k → p % 2 = cur % 2 → p ∈ ps
  | 0, _, _, _, _, _, h1, h2, _ => by omega
  | k + 1, cur, hchk, p, hp, h54, hlo, hhi, hmod => by
    simp only [checkOddIn, Bool.and_eq_true, Bool.or_eq_true, List.elem_eq_mem, decide_eq_true_eq] at hchk
    by_cases heq : p = cur
    · subst heq
      rcases hchk.1 with hdiv | hmem
      · exact absurd hp (not_prime_of_hasSmallOddDiv h54 hdiv)
      · exact hmem
    · exact checkOddIn_sound ps k (cur + 2) hchk.2 p hp h54 (by omega) (by omega) (by omega)

private lemma odd_chk_1 : checkOddIn (primesQ1) 311 96 = true := by decide
private lemma odd_chk_2 : checkOddIn (primesQ1) 503 96 = true := by decide
private lemma odd_chk_3 : checkOddIn (primesQ1 ++ primesQ2) 695 96 = true := by decide
private lemma odd_chk_4 : checkOddIn (primesQ2) 887 96 = true := by decide
private lemma odd_chk_5 : checkOddIn (primesQ2) 1079 96 = true := by decide
private lemma odd_chk_6 : checkOddIn (primesQ2) 1271 96 = true := by decide
private lemma odd_chk_7 : checkOddIn (primesQ2 ++ primesQ3) 1463 96 = true := by decide
private lemma odd_chk_8 : checkOddIn (primesQ3) 1655 96 = true := by decide
private lemma odd_chk_9 : checkOddIn (primesQ3) 1847 96 = true := by decide
private lemma odd_chk_10 : checkOddIn (primesQ3 ++ primesQ4) 2039 96 = true := by decide
private lemma odd_chk_11 : checkOddIn (primesQ4) 2231 96 = true := by decide
private lemma odd_chk_12 : checkOddIn (primesQ4) 2423 96 = true := by decide
private lemma odd_chk_13 : checkOddIn (primesQ4) 2615 95 = true := by decide

private lemma mem_primesList_of_prime {p : ℕ} (hp : p.Prime) (hlo : 311 ≤ p) (hhi : p ≤ 2803) :
    p ∈ primesList := by
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hsub1 : ∀ x ∈ primesQ1, x ∈ primesList := fun x hx => by
    simp only [primesList, List.mem_append]; exact Or.inl (Or.inl (Or.inl hx))
  have hsub2 : ∀ x ∈ primesQ2, x ∈ primesList := fun x hx => by
    simp only [primesList, List.mem_append]; exact Or.inl (Or.inl (Or.inr hx))
  have hsub3 : ∀ x ∈ primesQ3, x ∈ primesList := fun x hx => by
    simp only [primesList, List.mem_append]; exact Or.inl (Or.inr hx)
  have hsub4 : ∀ x ∈ primesQ4, x ∈ primesList := fun x hx => by
    simp only [primesList, List.mem_append]; exact Or.inr hx

  by_cases hc1 : p < 503
  · exact hsub1 p (checkOddIn_sound _ 96 311 odd_chk_1 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc2 : p < 695
  · exact hsub1 p (checkOddIn_sound _ 96 503 odd_chk_2 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc3 : p < 887
  · have hmem := checkOddIn_sound _ 96 695 odd_chk_3 p hp (by omega) (by omega) (by omega) (by omega)
    rw [List.mem_append] at hmem; exact hmem.elim (hsub1 p) (hsub2 p)
  by_cases hc4 : p < 1079
  · exact hsub2 p (checkOddIn_sound _ 96 887 odd_chk_4 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc5 : p < 1271
  · exact hsub2 p (checkOddIn_sound _ 96 1079 odd_chk_5 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc6 : p < 1463
  · exact hsub2 p (checkOddIn_sound _ 96 1271 odd_chk_6 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc7 : p < 1655
  · have hmem := checkOddIn_sound _ 96 1463 odd_chk_7 p hp (by omega) (by omega) (by omega) (by omega)
    rw [List.mem_append] at hmem; exact hmem.elim (hsub2 p) (hsub3 p)
  by_cases hc8 : p < 1847
  · exact hsub3 p (checkOddIn_sound _ 96 1655 odd_chk_8 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc9 : p < 2039
  · exact hsub3 p (checkOddIn_sound _ 96 1847 odd_chk_9 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc10 : p < 2231
  · have hmem := checkOddIn_sound _ 96 2039 odd_chk_10 p hp (by omega) (by omega) (by omega) (by omega)
    rw [List.mem_append] at hmem; exact hmem.elim (hsub3 p) (hsub4 p)
  by_cases hc11 : p < 2423
  · exact hsub4 p (checkOddIn_sound _ 96 2231 odd_chk_11 p hp (by omega) (by omega) (by omega) (by omega))
  by_cases hc12 : p < 2615
  · exact hsub4 p (checkOddIn_sound _ 96 2423 odd_chk_12 p hp (by omega) (by omega) (by omega) (by omega))
  · exact hsub4 p (checkOddIn_sound _ 95 2615 odd_chk_13 p hp (by omega) (by omega) (by omega) (by omega))

/- #### Verifier Functions (`hit2`, `hitWithP`, `filterMod357`, `checkLeaf`, `checkQ5..Q1`) -/

private def hit2B (q1 q2 x b : ℕ) : Bool :=
  let bq := b * q2
  if bq ≤ x then
    let rem := x - bq
    let a := rem / q1
    let c := rem % q1
    (in315 a && in315 c) || (1 ≤ a && in315 (a - 1) && in315 (c + q1))
  else false

private def hit1 (q1 x : ℕ) : Bool :=
  let a := x / q1
  let c := x % q1
  (in315 a && in315 c) || (1 ≤ a && in315 (a - 1) && in315 (c + q1))

private def hit2Rest (q1 q2 x : ℕ) : Bool :=
  hit2B q1 q2 x 1 || hit2B q1 q2 x 3 || hit2B q1 q2 x 4 ||
  hit2B q1 q2 x 5 || hit2B q1 q2 x 6 || hit2B q1 q2 x 7 ||
  hit2B q1 q2 x 8 || hit2B q1 q2 x 9 || hit2B q1 q2 x 10 || hit2B q1 q2 x 11

private def hit2 (q1 q2 x : ℕ) : Bool :=
  hit1 q1 x || hit2Rest q1 q2 x

private lemma hit2B_sound {q1 q2 x b : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (h311 : 311 ≤ q1) (h12 : q1 < q2)
    (hb : in315 b = true) (h : hit2B q1 q2 x b = true) :
    ∃ T ⊆ S0Finset q1 q2, ∑ i ∈ T, i = x := by
  simp only [hit2B] at h
  by_cases hle : b * q2 ≤ x
  · rw [if_pos hle] at h
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    set rem := x - b * q2
    set a := rem / q1
    set c := rem % q1
    have hrem : a * q1 + c = rem := by rw [mul_comm]; exact Nat.div_add_mod rem q1
    rcases h with ⟨ha, hc⟩ | ⟨⟨ha1, ha_sub⟩, hcq⟩
    · rcases S0_sum_repr hq1 hq2 h311 h12 ha hb hc with ⟨T, hT, hsum⟩
      exact ⟨T, hT, by omega⟩
    · rcases S0_sum_repr hq1 hq2 h311 h12 ha_sub hb hcq with ⟨T, hT, hsum⟩
      have h1 : (a - 1) * q1 + q1 = a * q1 := by
        have h1' : (a - 1) * q1 + q1 = (a - 1 + 1) * q1 := by ring
        rw [Nat.sub_add_cancel ha1] at h1'
        exact h1'
      exact ⟨T, hT, by omega⟩
  · rw [if_neg hle] at h; cases h

private lemma hit2_sound {q1 q2 x : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (h311 : 311 ≤ q1) (h12 : q1 < q2)
    (h : hit2 q1 q2 x = true) :
    ∃ T ⊆ S0Finset q1 q2, ∑ i ∈ T, i = x := by
  simp only [hit2, hit2Rest, Bool.or_eq_true] at h
  rcases h with h0 | (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · have hb0 : hit2B q1 q2 x 0 = true := by simpa [hit2B, hit1] using h0
    exact hit2B_sound hq1 hq2 h311 h12 (by decide) hb0
  all_goals exact hit2B_sound hq1 hq2 h311 h12 (by decide) h

private def buildMiss1 (q1 cur : ℕ) : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    let rest := buildMiss1 q1 (cur + 12) k
    if hit1 q1 cur then rest else cur :: rest

private lemma mem_buildMiss1 (q1 : ℕ) :
    ∀ k cur x, cur ≤ x → x < cur + 12 * k → x % 12 = cur % 12 →
      hit1 q1 x = false → x ∈ buildMiss1 q1 cur k
  | 0, _, _, h1, h2, _, _ => by omega
  | k + 1, cur, x, hlo, hhi, hmod, hmiss => by
    simp only [buildMiss1]
    by_cases heq : x = cur
    · subst heq
      rw [hmiss]; simp
    · have hrec := mem_buildMiss1 q1 k (cur + 12) x (by omega) (by omega) (by omega) hmiss
      split_ifs
      · exact hrec
      · exact List.mem_cons_of_mem cur hrec

private def getMiss1 (q1 : ℕ) : List ℕ :=
  buildMiss1 q1 630 302 ++ buildMiss1 q1 4254 302 ++ buildMiss1 q1 7878 302

private def getMiss2From (q1 q2 : ℕ) (miss1 : List ℕ) : List ℕ :=
  let hi := hiChk q1 q2
  miss1.filter (fun x => decide (x < hi) && !hit2Rest q1 q2 x)

private lemma mem_getMiss2From {q1 q2 x : ℕ}
    (h630 : 630 ≤ x) (hhi : x < hiChk q1 q2) (hhi_cap : hiChk q1 q2 ≤ 11500) (hmod : x % 12 = 6)
    (hmiss : hit2 q1 q2 x = false) :
    x ∈ getMiss2From q1 q2 (getMiss1 q1) := by
  simp only [hit2, Bool.or_eq_false_iff] at hmiss
  have h1 : x ∈ getMiss1 q1 := by
    simp only [getMiss1, List.mem_append]
    by_cases hc1 : x < 4254
    · exact Or.inl (Or.inl (mem_buildMiss1 q1 302 630 x h630 (by omega) (by omega) hmiss.1))
    by_cases hc2 : x < 7878
    · exact Or.inl (Or.inr (mem_buildMiss1 q1 302 4254 x (by omega) (by omega) (by omega) hmiss.1))
    · exact Or.inr (mem_buildMiss1 q1 302 7878 x (by omega) (by omega) (by omega) hmiss.1)
  simp only [getMiss2From, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
    Bool.not_eq_true']
  exact ⟨h1, hhi, hmiss.2⟩

private def hitWithP (q1 q2 p x : ℕ) : Bool :=
  (p ≤ x && in315 (x - p)) ||
  (p + q1 ≤ x && in315 (x - p - q1)) ||
  (p + q2 ≤ x && in315 (x - p - q2)) ||
  (3 * p ≤ x && in315 (x - 3 * p))

private lemma hitWithP_sound {n q1 q2 p x : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hp : p.Prime)
    (h311 : 311 ≤ q1) (h12 : q1 < q2) (h2p : q2 < p)
    (h315_dvd : 315 ∣ n) (hq1_dvd : q1 ∣ n) (hq2_dvd : q2 ∣ n) (h3p_dvd : 3 * p ∣ n)
    (h315_lt : 315 < n) (hq1_lt : q1 < n) (hq2_lt : q2 < n) (h3p_lt : 3 * p < n)
    (h : hitWithP q1 q2 p x = true) :
    ∃ T ⊆ n.properDivisors, ∑ i ∈ T, i = x := by
  have hndvd_315 : ∀ {r : ℕ}, r.Prime → 311 ≤ r → ¬ r ∣ 315 := by
    intro r hr hr311 hd
    have h315' : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315'] at hd
    rcases hr.dvd_mul.mp hd with h1 | h7
    · rcases hr.dvd_mul.mp h1 with h2 | h5
      · rcases hr.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have h315_sub : (315 : ℕ).divisors ⊆ n.properDivisors := fun y hy => by
    have h' := Nat.mem_divisors.mp hy
    exact Nat.mem_properDivisors.mpr ⟨dvd_trans h'.1 h315_dvd,
      lt_of_le_of_lt (Nat.le_of_dvd (by norm_num) h'.1) h315_lt⟩
  have hp_dvd : p ∣ n := dvd_trans (dvd_mul_left p 3) h3p_dvd
  have hp_mem : p ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hp_dvd, by omega⟩
  have h3p_mem : 3 * p ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨h3p_dvd, h3p_lt⟩
  have hq1_mem : q1 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hq1_dvd, hq1_lt⟩
  have hq2_mem : q2 ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨hq2_dvd, hq2_lt⟩
  have hnot_315 : ∀ r, r.Prime → 311 ≤ r → ∀ {T : Finset ℕ}, T ⊆ (315 : ℕ).divisors → r ∉ T := by
    intro r hr hr311 T hT hrT
    exact hndvd_315 hr hr311 (Nat.mem_divisors.mp (hT hrT)).1
  simp only [hitWithP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨hle, hin⟩ | ⟨hle, hin⟩) | ⟨hle, hin⟩) | ⟨hle, hin⟩
  · rcases in315_sound hin with ⟨T, hT, hsum⟩
    have hpT := hnot_315 p hp (by omega) hT
    refine ⟨insert p T, Finset.insert_subset hp_mem (Finset.Subset.trans hT h315_sub), ?_⟩
    rw [Finset.sum_insert hpT, hsum]; omega
  · rcases in315_sound hin with ⟨T, hT, hsum⟩
    have hq1T := hnot_315 q1 hq1 h311 hT
    have hpT := hnot_315 p hp (by omega) hT
    have hp_ins : p ∉ insert q1 T := by simp [Finset.mem_insert]; exact ⟨by omega, hpT⟩
    refine ⟨insert p (insert q1 T), Finset.insert_subset hp_mem
      (Finset.insert_subset hq1_mem (Finset.Subset.trans hT h315_sub)), ?_⟩
    rw [Finset.sum_insert hp_ins, Finset.sum_insert hq1T, hsum]; omega
  · rcases in315_sound hin with ⟨T, hT, hsum⟩
    have hq2T := hnot_315 q2 hq2 (by omega) hT
    have hpT := hnot_315 p hp (by omega) hT
    have hp_ins : p ∉ insert q2 T := by simp [Finset.mem_insert]; exact ⟨by omega, hpT⟩
    refine ⟨insert p (insert q2 T), Finset.insert_subset hp_mem
      (Finset.insert_subset hq2_mem (Finset.Subset.trans hT h315_sub)), ?_⟩
    rw [Finset.sum_insert hp_ins, Finset.sum_insert hq2T, hsum]; omega
  · rcases in315_sound hin with ⟨T, hT, hsum⟩
    have h3pT : 3 * p ∉ T := fun hmem =>
      hndvd_315 hp (by omega) (dvd_trans (dvd_mul_left p 3) (Nat.mem_divisors.mp (hT hmem)).1)
    refine ⟨insert (3 * p) T, Finset.insert_subset h3p_mem (Finset.Subset.trans hT h315_sub), ?_⟩
    rw [Finset.sum_insert h3pT, hsum]; omega

private def filterMod357 (s : ℕ) (miss : List ℕ) : List ℕ :=
  let m3 := s % 3 == 0
  let m5 := s % 5 == 0
  let m7 := s % 7 == 0
  miss.filter (fun x => (!m3 || x % 9 == 0) && (!m5 || x % 5 == 0) && (!m7 || x % 7 == 0))

private lemma mem_filterMod357 {n s x : ℕ} {miss : List ℕ}
    (hx : x ∈ miss) (h315_n : 315 ∣ n) (hs_sig : 624 * s ∣ sigma 1 n)
    (hx_eq : x = sigma 1 n - 2 * n) (_h2n : 2 * n < sigma 1 n) :
    x ∈ filterMod357 s miss := by
  simp only [filterMod357, List.mem_filter, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
  refine ⟨hx, ⟨?_, ?_⟩, ?_⟩
  · by_cases h3 : s % 3 = 0
    · right
      have hdvd_sig : 9 ∣ sigma 1 n := by
        have h1 : 3 ∣ s := Nat.dvd_of_mod_eq_zero h3
        have h2 : 9 ∣ 624 * s := by
          rcases h1 with ⟨k, rfl⟩
          exact ⟨208 * k, by ring⟩
        exact dvd_trans h2 hs_sig
      have hdvd_2n : 9 ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans (by norm_num : 9 ∣ 315) h315_n) 2
      rw [hx_eq]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd_sig hdvd_2n)
    · exact Or.inl h3
  · by_cases h5 : s % 5 = 0
    · right
      have hdvd_sig : 5 ∣ sigma 1 n := dvd_trans (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h5) 624) hs_sig
      have hdvd_2n : 5 ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans (by norm_num : 5 ∣ 315) h315_n) 2
      rw [hx_eq]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd_sig hdvd_2n)
    · exact Or.inl h5
  · by_cases h7 : s % 7 = 0
    · right
      have hdvd_sig : 7 ∣ sigma 1 n := dvd_trans (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero h7) 624) hs_sig
      have hdvd_2n : 7 ∣ 2 * n := dvd_mul_of_dvd_right (dvd_trans (by norm_num : 7 ∣ 315) h315_n) 2
      rw [hx_eq]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdvd_sig hdvd_2n)
    · exact Or.inl h7

private def checkLeafX (m s p5 gap x : ℕ) : Bool :=
  let rhs := 104 * s - x / 6
  if rhs % gap != 0 then true
  else
    let q6 := rhs / gap
    (q6 < p5 + 2) || (m * q6 > M_CAP_M) || (q6 % 2 == 0) ||
    ((q6 + 1) % 3 == 0 && x % 9 != 0) ||
    ((q6 + 1) % 5 == 0 && x % 5 != 0) ||
    ((q6 + 1) % 7 == 0 && x % 7 != 0)

private def checkLeaf (m s p5 : ℕ) (miss : List ℕ) : Bool :=
  if m * (p5 + 2) * (p5 + 2) ≤ M_CAP_M then false
  else
    let gap := 105 * m - 104 * s
    miss.all (checkLeafX m s p5 gap)

private lemma checkLeaf_sound {m s p5 q6 a6 δ : ℕ} {miss : List ℕ}
    (hchk : checkLeaf m s p5 miss = true)
    (hdef : 104 * s < 105 * m)
    (hq6 : q6.Prime) (hp5_ge3 : 3 ≤ p5) (hp5_odd : p5 % 2 = 1) (hp5_q6 : p5 < q6)
    (ha6 : 1 ≤ a6) (hcap : m * q6 ^ a6 ≤ M_CAP_M)
    (hδ_mem : δ ∈ miss) (hδ_mod6 : δ % 6 = 0)
    (hδ_eq : 624 * s * geomSum q6 a6 = 630 * m * q6 ^ a6 + δ) : False := by
  simp only [checkLeaf] at hchk
  by_cases hsq : m * (p5 + 2) * (p5 + 2) ≤ M_CAP_M
  · rw [if_pos hsq] at hchk; cases hchk
  · rw [if_neg hsq] at hchk
    have hq6_odd : q6 % 2 = 1 := by
      rcases hq6.eq_two_or_odd with rfl | hodd
      · omega
      · exact hodd
    have hq6_ge : p5 + 2 ≤ q6 := by omega
    have ha6_eq1 : a6 = 1 := by
      by_contra hne
      have hge2 : 2 ≤ a6 := by omega
      have h1 : (p5 + 2) * (p5 + 2) ≤ q6 ^ a6 := by
        calc (p5 + 2) * (p5 + 2) = (p5 + 2) ^ 2 := by ring
          _ ≤ q6 ^ 2 := Nat.pow_le_pow_left hq6_ge 2
          _ ≤ q6 ^ a6 := Nat.pow_le_pow_right hq6.pos hge2
      have h2 : m * (p5 + 2) * (p5 + 2) ≤ m * q6 ^ a6 := by
        calc m * (p5 + 2) * (p5 + 2) = m * ((p5 + 2) * (p5 + 2)) := by ring
          _ ≤ m * q6 ^ a6 := Nat.mul_le_mul_left m h1
      omega
    subst ha6_eq1
    rw [pow_one] at hcap
    have hx := List.all_eq_true.mp hchk δ hδ_mem
    simp only [checkLeafX] at hx
    set gap := 105 * m - 104 * s
    have hgap_pos : 0 < gap := by omega
    have hgs1 : geomSum q6 1 = q6 + 1 := by simp [geomSum]
    rw [hgs1, pow_one] at hδ_eq
    have h6 : 6 * (δ / 6) = δ := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hδ_mod6)
    have h624 : 624 * s * (q6 + 1) = 6 * (104 * s * (q6 + 1)) := by ring
    have h630 : 630 * m * q6 = 6 * (105 * m * q6) := by ring
    have hlin : 104 * s * (q6 + 1) = 105 * m * q6 + δ / 6 := by omega
    have hrhs_eq : 104 * s - δ / 6 = gap * q6 := by
      have h1 : gap * q6 + 104 * s * q6 = 105 * m * q6 := by
        rw [← add_mul, Nat.sub_add_cancel (le_of_lt hdef)]
      have h2 : 104 * s * (q6 + 1) = 104 * s * q6 + 104 * s := by ring
      omega
    have hmod0 : (104 * s - δ / 6) % gap = 0 := by
      rw [hrhs_eq, Nat.mul_mod_right]
    have hdiv_eq : (104 * s - δ / 6) / gap = q6 := by
      rw [hrhs_eq, Nat.mul_div_right _ hgap_pos]
    simp only [hmod0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hdiv_eq,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, bne_iff_ne, ne_eq] at hx
    rcases hx with (((((h1 | h2) | h3) | ⟨h3d, h9⟩) | ⟨h5d, h5⟩) | ⟨h7d, h7⟩)
    · omega
    · omega
    · omega
    · have h9sig : 9 ∣ 624 * s * (q6 + 1) := by
        rcases Nat.dvd_of_mod_eq_zero h3d with ⟨k, hk⟩
        exact ⟨208 * s * k, by rw [hk]; ring⟩
      have h9m : 9 ∣ 630 * m * q6 := ⟨70 * m * q6, by ring⟩
      have h9δ : 9 ∣ δ := by
        have : δ = 624 * s * (q6 + 1) - 630 * m * q6 := by omega
        rw [this]; exact Nat.dvd_sub h9sig h9m
      exact h9 (Nat.mod_eq_zero_of_dvd h9δ)
    · have h5sig : 5 ∣ 624 * s * (q6 + 1) := by
        rcases Nat.dvd_of_mod_eq_zero h5d with ⟨k, hk⟩
        exact ⟨624 * s * k, by rw [hk]; ring⟩
      have h5m : 5 ∣ 630 * m * q6 := ⟨126 * m * q6, by ring⟩
      have h5δ : 5 ∣ δ := by
        have : δ = 624 * s * (q6 + 1) - 630 * m * q6 := by omega
        rw [this]; exact Nat.dvd_sub h5sig h5m
      exact h5 (Nat.mod_eq_zero_of_dvd h5δ)
    · have h7sig : 7 ∣ 624 * s * (q6 + 1) := by
        rcases Nat.dvd_of_mod_eq_zero h7d with ⟨k, hk⟩
        exact ⟨624 * s * k, by rw [hk]; ring⟩
      have h7m : 7 ∣ 630 * m * q6 := ⟨90 * m * q6, by ring⟩
      have h7δ : 7 ∣ δ := by
        have : δ = 624 * s * (q6 + 1) - 630 * m * q6 := by omega
        rw [this]; exact Nat.dvd_sub h7sig h7m
      exact h7 (Nat.mod_eq_zero_of_dvd h7δ)

/- #### Level 5 (`q5`), Level 4 (`q4`), Level 3 (`q3`), Level 2 (`q2`), Level 1 (`q1`) -/

private def checkQ5Pows (m4 s4 p : ℕ) (pmiss : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, ga =>
    if m4 * pa * (p + 2) > M_CAP_M then true
    else
      let m5 := m4 * pa
      let s5 := s4 * ga
      let ok :=
        if 104 * s5 < 105 * m5 then
          if 104 * s5 * (p + 2) > 105 * m5 * (p + 1) then
            let nmiss := filterMod357 s5 pmiss
            if nmiss.isEmpty then true else checkLeaf m5 s5 p nmiss
          else true
        else true
      ok && checkQ5Pows m4 s4 p pmiss fuel (pa * p) (ga * p + 1)

private lemma primesList_len_le : primesList.length ≤ 400 := by
  have h1 : primesQ1.length ≤ 100 := by decide
  have h2 : primesQ2.length ≤ 100 := by decide
  have h3 : primesQ3.length ≤ 100 := by decide
  have h4 : primesQ4.length ≤ 100 := by decide
  simp only [primesList, List.length_append]
  omega

private inductive ScanRes
  | done
  | fail
  | cont (rest : List ℕ)

private def scanLin (f : ℕ → List ℕ → Option Bool) : List ℕ → Bool
  | [] => false
  | p :: rest =>
    match f p rest with
    | none => true
    | some true => scanLin f rest
    | some false => false

private def scanBlock (f : ℕ → List ℕ → Option Bool) : ℕ → List ℕ → ScanRes
  | 0, ps => .cont ps
  | _ + 1, [] => .fail
  | k + 1, p :: rest =>
    match f p rest with
    | none => .done
    | some false => .fail
    | some true => scanBlock f k rest

private def scanFast (f : ℕ → List ℕ → Option Bool) : ℕ → List ℕ → Bool
  | 0, _ => false
  | fuel + 1, ps =>
    match scanBlock f 16 ps with
    | .done => true
    | .fail => false
    | .cont rest => scanFast f fuel rest

private lemma scanLin_of_scanBlock (f : ℕ → List ℕ → Option Bool) :
    ∀ k ps,
      (scanBlock f k ps = .done → scanLin f ps = true) ∧
      (∀ rest, scanBlock f k ps = .cont rest → scanLin f rest = true → scanLin f ps = true)
  | 0, ps => ⟨fun h => (by cases h), fun rest h hr => by cases h; exact hr⟩
  | _ + 1, [] => ⟨fun h => (by cases h), fun _ h _ => (by cases h)⟩
  | k + 1, p :: rest => by
    have ih := scanLin_of_scanBlock f k rest
    simp only [scanBlock, scanLin]
    cases hf : f p rest with
    | none => exact ⟨fun _ => rfl, fun _ h _ => (by cases h)⟩
    | some b =>
      cases b with
      | false => exact ⟨fun h => (by cases h), fun _ h _ => (by cases h)⟩
      | true => exact ih

private lemma scanLin_of_scanFast (f : ℕ → List ℕ → Option Bool) :
    ∀ fuel ps, scanFast f fuel ps = true → scanLin f ps = true
  | 0, _, h => by cases h
  | fuel + 1, ps, h => by
    simp only [scanFast] at h
    cases hb : scanBlock f 16 ps with
    | done => exact (scanLin_of_scanBlock f 16 ps).1 hb
    | fail => rw [hb] at h; cases h
    | cont rest =>
      rw [hb] at h
      exact (scanLin_of_scanBlock f 16 ps).2 rest hb (scanLin_of_scanFast f fuel rest h)

private lemma scanBlock_of_scanLin (f : ℕ → List ℕ → Option Bool) :
    ∀ k ps, scanLin f ps = true →
      scanBlock f k ps = .done ∨
      ∃ rest, scanBlock f k ps = .cont rest ∧ rest.length + k = ps.length ∧ scanLin f rest = true
  | 0, ps, h => Or.inr ⟨ps, rfl, by omega, h⟩
  | _ + 1, [], h => by cases h
  | k + 1, p :: rest, h => by
    simp only [scanLin] at h
    simp only [scanBlock]
    cases hf : f p rest with
    | none => exact Or.inl rfl
    | some b =>
      rw [hf] at h
      cases b with
      | false => cases h
      | true =>
        rcases scanBlock_of_scanLin f k rest h with hdone | ⟨r, hr, hlen, hlin⟩
        · exact Or.inl hdone
        · exact Or.inr ⟨r, hr, by simp [List.length_cons]; omega, hlin⟩

private lemma scanFast_of_scanLin (f : ℕ → List ℕ → Option Bool) :
    ∀ fuel ps, ps.length ≤ 16 * fuel → scanLin f ps = true → scanFast f fuel ps = true
  | 0, [], _, h => by cases h
  | 0, _ :: _, hlen, _ => by simp at hlen
  | fuel + 1, ps, hlen, h => by
    simp only [scanFast]
    rcases scanBlock_of_scanLin f 16 ps h with hdone | ⟨rest, hcont, hrlen, hlin⟩
    · rw [hdone]
    · rw [hcont]
      exact scanFast_of_scanLin f fuel rest (by omega) hlin

private def stepQ5 (q1 q2 m4 s4 : ℕ) (miss : List ℕ) (p : ℕ) (_rest : List ℕ) : Option Bool :=
  if m4 * p * p > M_CAP_M then none
  else if 104 * s4 * p * p ≤ 105 * m4 * (p - 1) * (p - 1) then none
  else
    let pmiss := miss.filter (fun x => !hitWithP q1 q2 p x)
    some (if pmiss.isEmpty then true else checkQ5Pows m4 s4 p pmiss 8 p (p + 1))

private def checkQ5 (q1 q2 m4 s4 : ℕ) (miss : List ℕ) (ps : List ℕ) : Bool :=
  scanFast (stepQ5 q1 q2 m4 s4 miss) 25 ps

private def checkQ4Pows (q1 q2 m3 s3 p : ℕ) (rest pmiss : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, ga =>
    if m3 * pa * (p + 2) * (p + 2) > M_CAP_M then true
    else
      let m4 := m3 * pa
      let s4 := s3 * ga
      let ok :=
        if 104 * s4 < 105 * m4 then
          if 104 * s4 * (p + 2) * (p + 2) > 105 * m4 * (p + 1) * (p + 1) then
            let nmiss := filterMod357 s4 pmiss
            if nmiss.isEmpty then true else checkQ5 q1 q2 m4 s4 nmiss rest
          else true
        else true
      ok && checkQ4Pows q1 q2 m3 s3 p rest pmiss fuel (pa * p) (ga * p + 1)

private def stepQ4 (q1 q2 m3 s3 : ℕ) (miss : List ℕ) (p : ℕ) (rest : List ℕ) : Option Bool :=
  if m3 * p * p * p > M_CAP_M then none
  else if 104 * s3 * p * p * p ≤ 105 * m3 * (p - 1) * (p - 1) * (p - 1) then none
  else
    let pmiss := miss.filter (fun x => !hitWithP q1 q2 p x)
    some (if pmiss.isEmpty then true else checkQ4Pows q1 q2 m3 s3 p rest pmiss 8 p (p + 1))

private def checkQ4 (q1 q2 m3 s3 : ℕ) (miss : List ℕ) (ps : List ℕ) : Bool :=
  scanFast (stepQ4 q1 q2 m3 s3 miss) 25 ps

private def checkQ3Pows (q1 q2 m2 s2 p : ℕ) (rest pmiss : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa, ga =>
    if m2 * pa * (p + 2) * (p + 2) * (p + 2) > M_CAP_M then true
    else
      let m3 := m2 * pa
      let s3 := s2 * ga
      let ok :=
        if 104 * s3 < 105 * m3 then
          if 104 * s3 * (p + 2) * (p + 2) * (p + 2) > 105 * m3 * (p + 1) * (p + 1) * (p + 1) then
            let nmiss := filterMod357 s3 pmiss
            if nmiss.isEmpty then true else checkQ4 q1 q2 m3 s3 nmiss rest
          else true
        else true
      ok && checkQ3Pows q1 q2 m2 s2 p rest pmiss fuel (pa * p) (ga * p + 1)

private def stepQ3 (q1 q2 m2 s2 : ℕ) (miss : List ℕ) (p : ℕ) (rest : List ℕ) : Option Bool :=
  if m2 * p * p * p * p > M_CAP_M then none
  else if 104 * s2 * p * p * p * p ≤ 105 * m2 * (p - 1) * (p - 1) * (p - 1) * (p - 1) then none
  else
    let pmiss := miss.filter (fun x => !hitWithP q1 q2 p x)
    some (if pmiss.isEmpty then true else checkQ3Pows q1 q2 m2 s2 p rest pmiss 8 p (p + 1))

private def checkQ3 (q1 q2 m2 s2 : ℕ) (miss : List ℕ) (ps : List ℕ) : Bool :=
  scanFast (stepQ3 q1 q2 m2 s2 miss) 25 ps

private def checkQ3Take (q1 q2 m2 s2 : ℕ) (miss : List ℕ) (k : ℕ) (ps : List ℕ) : Bool :=
  match scanBlock (stepQ3 q1 q2 m2 s2 miss) k ps with
  | .fail => false
  | _ => true

private lemma checkQ3_of_take_drop (q1 q2 m2 s2 : ℕ) (miss : List ℕ)
    (k : ℕ) (ps : List ℕ) (hlen : ps.length ≤ 400)
    (htake : checkQ3Take q1 q2 m2 s2 miss k ps = true)
    (hdrop : checkQ3 q1 q2 m2 s2 miss (ps.drop k) = true) :
    checkQ3 q1 q2 m2 s2 miss ps = true := by
  refine scanFast_of_scanLin _ 25 ps (by omega) ?_
  have hlin_drop := scanLin_of_scanFast _ 25 (ps.drop k) hdrop
  have hdrop_eq : ∀ n (l : List ℕ) rest,
      scanBlock (stepQ3 q1 q2 m2 s2 miss) n l = .cont rest → rest = l.drop n := by
    intro n
    induction n with
    | zero => intro l rest h; cases h; rfl
    | succ n ih =>
      intro l rest h
      cases l with
      | nil => cases h
      | cons p r =>
        simp only [scanBlock] at h
        cases hf : stepQ3 q1 q2 m2 s2 miss p r with
        | none => rw [hf] at h; cases h
        | some b =>
          rw [hf] at h
          cases b with
          | false => cases h
          | true => exact ih r rest h
  simp only [checkQ3Take] at htake
  cases hb : scanBlock (stepQ3 q1 q2 m2 s2 miss) k ps with
  | fail => rw [hb] at htake; cases htake
  | done => exact (scanLin_of_scanBlock _ k ps).1 hb
  | cont rest =>
    have hreq := hdrop_eq k ps rest hb
    rw [← hreq] at hlin_drop
    exact (scanLin_of_scanBlock _ k ps).2 rest hb hlin_drop

private def checkQ2Pows (q1 q2 pa1 ga1 : ℕ) (rest2 miss2 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa2, ga2 =>
    if pa1 * pa2 * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) > M_CAP_M then true
    else
      let m2 := pa1 * pa2
      let s2 := ga1 * ga2
      let ok :=
        if 104 * s2 < 105 * m2 then
          if 104 * s2 * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) >
             105 * m2 * (q2 + 1) * (q2 + 1) * (q2 + 1) * (q2 + 1) then
            let nmiss := filterMod357 s2 miss2
            if nmiss.isEmpty then true else checkQ3 q1 q2 m2 s2 nmiss rest2
          else true
        else true
      ok && checkQ2Pows q1 q2 pa1 ga1 rest2 miss2 fuel (pa2 * q2) (ga2 * q2 + 1)

private def checkQ1PowsForQ2 (q1 q2 : ℕ) (rest2 miss2 : List ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | fuel + 1, pa1, ga1 =>
    if pa1 * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) > M_CAP_M then true
    else
      let ok :=
        if pa1 * q2 * q2 * q2 * q2 * q2 ≤ M_CAP_M &&
           104 * ga1 * q2 * q2 * q2 * q2 * q2 > 105 * pa1 * (q2 - 1) * (q2 - 1) * (q2 - 1) * (q2 - 1) * (q2 - 1) then
          checkQ2Pows q1 q2 pa1 ga1 rest2 miss2 8 q2 (q2 + 1)
        else true
      ok && checkQ1PowsForQ2 q1 q2 rest2 miss2 fuel (pa1 * q1) (ga1 * q1 + 1)

private def checkQ2Pair (q1 q2 : ℕ) (miss1 rest2 : List ℕ) : Bool :=
  let miss2 := getMiss2From q1 q2 miss1
  if miss2.isEmpty then true
  else checkQ1PowsForQ2 q1 q2 rest2 miss2 8 q1 (q1 + 1)

private def checkQ2List (q1 : ℕ) (miss1 : List ℕ) : List ℕ → Bool
  | [] => true
  | q2 :: rest2 =>
    if q2 > 788 then true
    else checkQ2Pair q1 q2 miss1 rest2 && checkQ2List q1 miss1 rest2

private def checkQ2Take (q1 : ℕ) (miss1 : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, q2 :: rest2 =>
    if q2 > 788 then true
    else checkQ2Pair q1 q2 miss1 rest2 && checkQ2Take q1 miss1 k rest2

private lemma checkQ2List_of_take_drop (q1 : ℕ) (miss1 : List ℕ) :
    ∀ k ps, checkQ2Take q1 miss1 k ps = true → checkQ2List q1 miss1 (ps.drop k) = true → checkQ2List q1 miss1 ps = true
  | 0, ps, _, hdrop => by simpa using hdrop
  | _ + 1, [], _, _ => rfl
  | k + 1, q2 :: rest2, htake, hdrop => by
    simp only [checkQ2Take] at htake
    simp only [checkQ2List]
    split_ifs at htake ⊢ with h788
    · rfl
    · simp only [Bool.and_eq_true] at htake ⊢
      exact ⟨htake.1, checkQ2List_of_take_drop q1 miss1 k rest2 htake.2 (by simpa using hdrop)⟩

private def checkQ1List : List ℕ → Bool
  | [] => true
  | q1 :: rest1 =>
    if q1 > 613 then true
    else checkQ2List q1 (getMiss1 q1) rest1 && checkQ1List rest1

private def checkQ1Take : ℕ → List ℕ → Bool
  | 0, _ => true
  | _, [] => true
  | k + 1, q1 :: rest1 =>
    if q1 > 613 then true
    else checkQ2List q1 (getMiss1 q1) rest1 && checkQ1Take k rest1

private lemma checkQ1List_of_take_drop :
    ∀ k ps, checkQ1Take k ps = true → checkQ1List (ps.drop k) = true → checkQ1List ps = true
  | 0, ps, _, hdrop => by simpa using hdrop
  | _ + 1, [], _, _ => rfl
  | k + 1, q1 :: rest1, htake, hdrop => by
    simp only [checkQ1Take] at htake
    simp only [checkQ1List]
    split_ifs at htake ⊢ with h613
    · rfl
    · simp only [Bool.and_eq_true] at htake ⊢
      exact ⟨htake.1, checkQ1List_of_take_drop k rest1 htake.2 (by simpa using hdrop)⟩

/- #### Soundness Proofs for `checkQ5`, `checkQ4`, `checkQ3`, `checkQ2`, `checkQ1` -/

-- Helper: abundancy contradiction when remaining primes >= b
private lemma abund_cut1 {m s q6 a6 b : ℕ}
    (hb : 2 ≤ b) (hq6 : b ≤ q6)
    (hcut : 104 * s * b ≤ 105 * m * (b - 1))
    (hab : 105 * m * q6 ^ a6 < 104 * s * geomSum q6 a6) : False := by
  have g6 := geomSum_lt_bound hb hq6 (a := a6)
  have h1 : 104 * s * geomSum q6 a6 * (b - 1) < 104 * s * (q6 ^ a6 * b) := by
    have hs : 0 < 104 * s := by
      have : 0 < 104 * s * geomSum q6 a6 := by omega
      exact Nat.pos_of_mul_pos_right this
    calc 104 * s * geomSum q6 a6 * (b - 1)
        = 104 * s * (geomSum q6 a6 * (b - 1)) := by ring
      _ < 104 * s * (q6 ^ a6 * b) := Nat.mul_lt_mul_of_pos_left g6 hs
  have h2 : 104 * s * (q6 ^ a6 * b) ≤ 105 * m * q6 ^ a6 * (b - 1) := by
    calc 104 * s * (q6 ^ a6 * b) = (104 * s * b) * q6 ^ a6 := by ring
      _ ≤ (105 * m * (b - 1)) * q6 ^ a6 := Nat.mul_le_mul_right _ hcut
      _ = 105 * m * q6 ^ a6 * (b - 1) := by ring
  have h3 := Nat.mul_lt_mul_of_pos_right hab (show 0 < b - 1 by omega)
  exact lt_asymm (lt_of_lt_of_le h1 h2) h3

private lemma abund_cut2 {m s q5 q6 a5 a6 b : ℕ}
    (hb : 2 ≤ b) (hq5 : b ≤ q5) (hq6 : b ≤ q6)
    (hcut : 104 * s * b * b ≤ 105 * m * (b - 1) * (b - 1))
    (hab : 105 * m * (q5 ^ a5 * q6 ^ a6) < 104 * s * (geomSum q5 a5 * geomSum q6 a6)) : False := by
  have g5 := geomSum_lt_bound hb hq5 (a := a5)
  have g6 := geomSum_lt_bound hb hq6 (a := a6)
  have gp := Nat.mul_lt_mul'' g5 g6
  have hs : 0 < 104 * s := by
    have : 0 < 104 * s * (geomSum q5 a5 * geomSum q6 a6) := by omega
    exact Nat.pos_of_mul_pos_right this
  have h1 : 104 * s * (geomSum q5 a5 * geomSum q6 a6) * ((b - 1) * (b - 1)) <
      104 * s * (q5 ^ a5 * q6 ^ a6 * (b * b)) := by
    have hL : 104 * s * (geomSum q5 a5 * geomSum q6 a6) * ((b - 1) * (b - 1)) =
        104 * s * ((geomSum q5 a5 * (b - 1)) * (geomSum q6 a6 * (b - 1))) := by ring
    have hR : 104 * s * ((q5 ^ a5 * b) * (q6 ^ a6 * b)) =
        104 * s * (q5 ^ a5 * q6 ^ a6 * (b * b)) := by ring
    rw [hL, ← hR]
    exact Nat.mul_lt_mul_of_pos_left gp hs
  have h2 : 104 * s * (q5 ^ a5 * q6 ^ a6 * (b * b)) ≤
      105 * m * (q5 ^ a5 * q6 ^ a6) * ((b - 1) * (b - 1)) := by
    calc 104 * s * (q5 ^ a5 * q6 ^ a6 * (b * b))
        = (104 * s * b * b) * (q5 ^ a5 * q6 ^ a6) := by ring
      _ ≤ (105 * m * (b - 1) * (b - 1)) * (q5 ^ a5 * q6 ^ a6) := Nat.mul_le_mul_right _ hcut
      _ = 105 * m * (q5 ^ a5 * q6 ^ a6) * ((b - 1) * (b - 1)) := by ring
  have h3 := Nat.mul_lt_mul_of_pos_right hab (show 0 < (b - 1) * (b - 1) by exact Nat.mul_pos (by omega) (by omega))
  exact lt_asymm (lt_of_lt_of_le h1 h2) h3

private lemma abund_cut3 {m s q4 q5 q6 a4 a5 a6 b : ℕ}
    (hb : 2 ≤ b) (hq4 : b ≤ q4) (hq5 : b ≤ q5) (hq6 : b ≤ q6)
    (hcut : 104 * s * b * b * b ≤ 105 * m * (b - 1) * (b - 1) * (b - 1))
    (hab : 105 * m * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
      104 * s * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) : False := by
  have gp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (geomSum_lt_bound hb hq4 (a := a4))
    (geomSum_lt_bound hb hq5 (a := a5))) (geomSum_lt_bound hb hq6 (a := a6))
  have hs : 0 < 104 * s := by
    have : 0 < 104 * s * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by omega
    exact Nat.pos_of_mul_pos_right this
  have h1 : 104 * s * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) * ((b - 1) * (b - 1) * (b - 1)) <
      104 * s * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b)) := by
    have hL : 104 * s * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) * ((b - 1) * (b - 1) * (b - 1)) =
        104 * s * ((geomSum q4 a4 * (b - 1)) * (geomSum q5 a5 * (b - 1)) * (geomSum q6 a6 * (b - 1))) := by ring
    have hR : 104 * s * ((q4 ^ a4 * b) * (q5 ^ a5 * b) * (q6 ^ a6 * b)) =
        104 * s * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b)) := by ring
    rw [hL, ← hR]; exact Nat.mul_lt_mul_of_pos_left gp hs
  have h2 : 104 * s * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b)) ≤
      105 * m * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) * ((b - 1) * (b - 1) * (b - 1)) := by
    calc 104 * s * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b))
        = (104 * s * b * b * b) * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := by ring
      _ ≤ (105 * m * (b - 1) * (b - 1) * (b - 1)) * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := Nat.mul_le_mul_right _ hcut
      _ = 105 * m * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) * ((b - 1) * (b - 1) * (b - 1)) := by ring
  have h3 := Nat.mul_lt_mul_of_pos_right hab (show 0 < (b - 1) * (b - 1) * (b - 1) by exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega))
  exact lt_asymm (lt_of_lt_of_le h1 h2) h3

private lemma abund_cut4 {m s q3 q4 q5 q6 a3 a4 a5 a6 b : ℕ}
    (hb : 2 ≤ b) (hq3 : b ≤ q3) (hq4 : b ≤ q4) (hq5 : b ≤ q5) (hq6 : b ≤ q6)
    (hcut : 104 * s * b * b * b * b ≤ 105 * m * (b - 1) * (b - 1) * (b - 1) * (b - 1))
    (hab : 105 * m * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
      104 * s * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) : False := by
  have gp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
    (geomSum_lt_bound hb hq3 (a := a3)) (geomSum_lt_bound hb hq4 (a := a4)))
    (geomSum_lt_bound hb hq5 (a := a5))) (geomSum_lt_bound hb hq6 (a := a6))
  have hs : 0 < 104 * s := by
    have : 0 < 104 * s * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by omega
    exact Nat.pos_of_mul_pos_right this
  have h1 : 104 * s * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) *
      ((b - 1) * (b - 1) * (b - 1) * (b - 1)) <
      104 * s * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b)) := by
    have hL : 104 * s * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) *
        ((b - 1) * (b - 1) * (b - 1) * (b - 1)) =
        104 * s * ((geomSum q3 a3 * (b - 1)) * (geomSum q4 a4 * (b - 1)) *
          (geomSum q5 a5 * (b - 1)) * (geomSum q6 a6 * (b - 1))) := by ring
    have hR : 104 * s * ((q3 ^ a3 * b) * (q4 ^ a4 * b) * (q5 ^ a5 * b) * (q6 ^ a6 * b)) =
        104 * s * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b)) := by ring
    rw [hL, ← hR]; exact Nat.mul_lt_mul_of_pos_left gp hs
  have h2 : 104 * s * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b)) ≤
      105 * m * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) * ((b - 1) * (b - 1) * (b - 1) * (b - 1)) := by
    calc 104 * s * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b))
        = (104 * s * b * b * b * b) * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := by ring
      _ ≤ (105 * m * (b - 1) * (b - 1) * (b - 1) * (b - 1)) * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) :=
        Nat.mul_le_mul_right _ hcut
      _ = 105 * m * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) * ((b - 1) * (b - 1) * (b - 1) * (b - 1)) := by ring
  have h3 := Nat.mul_lt_mul_of_pos_right hab
    (show 0 < (b - 1) * (b - 1) * (b - 1) * (b - 1) by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega))
  exact lt_asymm (lt_of_lt_of_le h1 h2) h3

private lemma abund_cut5 {m s q2 q3 q4 q5 q6 a2 a3 a4 a5 a6 b : ℕ}
    (hb : 2 ≤ b) (hq2 : b ≤ q2) (hq3 : b ≤ q3) (hq4 : b ≤ q4) (hq5 : b ≤ q5) (hq6 : b ≤ q6)
    (hcut : 104 * s * b * b * b * b * b ≤ 105 * m * (b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1))
    (hab : 105 * m * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
      104 * s * (geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) : False := by
  have gp := Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul'' (Nat.mul_lt_mul''
    (geomSum_lt_bound hb hq2 (a := a2)) (geomSum_lt_bound hb hq3 (a := a3)))
    (geomSum_lt_bound hb hq4 (a := a4))) (geomSum_lt_bound hb hq5 (a := a5)))
    (geomSum_lt_bound hb hq6 (a := a6))
  have hs : 0 < 104 * s := by
    have : 0 < 104 * s * (geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by omega
    exact Nat.pos_of_mul_pos_right this
  have h1 : 104 * s * (geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) *
      ((b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1)) <
      104 * s * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b * b)) := by
    have hL : 104 * s * (geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) *
        ((b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1)) =
        104 * s * ((geomSum q2 a2 * (b - 1)) * (geomSum q3 a3 * (b - 1)) * (geomSum q4 a4 * (b - 1)) *
          (geomSum q5 a5 * (b - 1)) * (geomSum q6 a6 * (b - 1))) := by ring
    have hR : 104 * s * ((q2 ^ a2 * b) * (q3 ^ a3 * b) * (q4 ^ a4 * b) * (q5 ^ a5 * b) * (q6 ^ a6 * b)) =
        104 * s * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b * b)) := by ring
    rw [hL, ← hR]; exact Nat.mul_lt_mul_of_pos_left gp hs
  have h2 : 104 * s * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b * b)) ≤
      105 * m * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) *
        ((b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1)) := by
    calc 104 * s * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 * (b * b * b * b * b))
        = (104 * s * b * b * b * b * b) * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := by ring
      _ ≤ (105 * m * (b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1)) *
            (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := Nat.mul_le_mul_right _ hcut
      _ = 105 * m * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) *
            ((b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1)) := by ring
  have h3 := Nat.mul_lt_mul_of_pos_right hab
    (show 0 < (b - 1) * (b - 1) * (b - 1) * (b - 1) * (b - 1) by exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) (by omega)) (by omega))
  exact lt_asymm (lt_of_lt_of_le h1 h2) h3

-- Helper: suffix completeness property for sorted prime lists
private def SuffixComplete (lo : ℕ) (ps : List ℕ) : Prop :=
  ps.Pairwise (· < ·) ∧ (∀ x ∈ ps, 2 ≤ x ∧ x ≤ 2803) ∧ ∀ p, p.Prime → lo ≤ p → p ≤ 2803 → p ∈ ps

private lemma suffixComplete_tail {lo p : ℕ} {rest : List ℕ}
    (hs : SuffixComplete lo (p :: rest)) (hlo : lo ≤ p) :
    SuffixComplete (p + 1) rest := by
  rcases hs with ⟨hpw, hbnd, hmem⟩
  rw [List.pairwise_cons] at hpw
  refine ⟨hpw.2, fun x hx => hbnd x (List.mem_cons_of_mem p hx), fun q hq hqlo hqhi => ?_⟩
  rcases List.mem_cons.mp (hmem q hq (by omega) hqhi) with rfl | hrest
  · omega
  · exact hrest


private lemma suffixComplete_cons_gt {lo p : ℕ} {rest : List ℕ}
    (hs : SuffixComplete lo (p :: rest)) (h : p < lo) :
    SuffixComplete lo rest := by
  rcases hs with ⟨hpw, hbnd, hmem⟩
  rw [List.pairwise_cons] at hpw
  refine ⟨hpw.2, fun x hx => hbnd x (List.mem_cons_of_mem p hx), fun q hq hqlo hqhi => ?_⟩
  rcases List.mem_cons.mp (hmem q hq hqlo hqhi) with rfl | hrest
  · omega
  · exact hrest

-- Context bundle for a candidate counterexample n = 315 * q1^a1 * ... * q6^a6
private structure CandCtx (n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ) : Prop where
  hab : n.Abundant
  hnotpp : ¬ n.Pseudoperfect
  hdef : ∀ d ∈ n.properDivisors, d.Deficient
  hq1 : q1.Prime
  hq2 : q2.Prime
  hq3 : q3.Prime
  hq4 : q4.Prime
  hq5 : q5.Prime
  hq6 : q6.Prime
  h311 : 311 ≤ q1
  h613 : q1 ≤ 613
  h12 : q1 < q2
  h23 : q2 < q3
  h34 : q3 < q4
  h45 : q4 < q5
  h56 : q5 < q6
  ha1 : 1 ≤ a1
  ha2 : 1 ≤ a2
  ha3 : 1 ≤ a3
  ha4 : 1 ≤ a4
  ha5 : 1 ≤ a5
  ha6 : 1 ≤ a6
  hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6
  hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
    geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6
  hcap : q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M
  hδ_mod12 : (sigma 1 n - 2 * n) % 12 = 6

private lemma CandCtx.hn_pos {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6) : 0 < n := by
  rw [C.hn_eq]
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (by norm_num) (Nat.pow_pos C.hq1.pos)) (Nat.pow_pos C.hq2.pos)) (Nat.pow_pos C.hq3.pos))
    (Nat.pow_pos C.hq4.pos)) (Nat.pow_pos C.hq5.pos)) (Nat.pow_pos C.hq6.pos)

private lemma CandCtx.h2n_lt {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6) : 2 * n < sigma 1 n :=
  (abundant_iff_two_mul_lt_sigma C.hn_pos).mp C.hab

private lemma CandCtx.not_hitWithP {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 p : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    (hp : p.Prime) (h2p : q2 < p) (hp_dvd : p ∣ q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) :
    hitWithP q1 q2 p (sigma 1 n - 2 * n) = false := by
  by_contra h
  simp only [Bool.not_eq_false] at h
  have h315_dvd : 315 ∣ n := by rw [C.hn_eq]; exact ⟨q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by ring⟩
  have hq1_dvd : q1 ∣ n := by
    rw [C.hn_eq]
    have h1 : q1 ∣ q1 ^ a1 := dvd_pow_self q1 (by have := C.ha1; omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 315) _) _) _) _) _
  have hq2_dvd : q2 ∣ n := by
    rw [C.hn_eq]
    have h1 : q2 ∣ q2 ^ a2 := dvd_pow_self q2 (by have := C.ha2; omega)
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_right h1 _) _) _) _) _
  have h3p_dvd : 3 * p ∣ n := by
    rw [C.hn_eq]
    have h1 : n = 315 * q1 ^ a1 * q2 ^ a2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := by
      rw [C.hn_eq]; ring
    have h3 : 3 ∣ 315 * q1 ^ a1 * q2 ^ a2 := ⟨105 * q1 ^ a1 * q2 ^ a2, by ring⟩
    have := mul_dvd_mul h3 hp_dvd
    simpa [mul_assoc] using this
  have h3p_lt : 3 * p < n := by
    have h1 : 3 * p ≤ 315 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) :=
      Nat.mul_le_mul (by norm_num) (Nat.le_of_dvd (by
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos C.hq3.pos) (Nat.pow_pos C.hq4.pos))
          (Nat.pow_pos C.hq5.pos)) (Nat.pow_pos C.hq6.pos)) hp_dvd)
    have h2 : 315 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) < n := by
      rw [C.hn_eq]
      have hq12 : 1 < q1 ^ a1 * q2 ^ a2 := by
        have h1 : 1 < q1 ^ a1 := lt_of_lt_of_le C.hq1.one_lt (pow_ge_base C.ha1)
        exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq2.pos))
      have hpos : 0 < 315 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := by
        exact Nat.mul_pos (by norm_num) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos C.hq3.pos)
          (Nat.pow_pos C.hq4.pos)) (Nat.pow_pos C.hq5.pos)) (Nat.pow_pos C.hq6.pos))
      have hmul := Nat.mul_lt_mul_of_pos_left hq12 hpos
      linarith
    omega
  have hq2_lt : q2 < n := by
    have h1 := pow_ge_base C.ha2 (q := q2)
    have h2 : q2 ^ a2 ≤ n := Nat.le_of_dvd C.hn_pos (by
      rw [C.hn_eq]; exact ⟨315 * q1 ^ a1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by ring⟩)
    have h3 : 315 * q2 ^ a2 ≤ n := by
      rw [C.hn_eq]
      have : 1 ≤ q1 ^ a1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos C.hq1.pos)
          (Nat.pow_pos C.hq3.pos)) (Nat.pow_pos C.hq4.pos)) (Nat.pow_pos C.hq5.pos))
          (Nat.pow_pos C.hq6.pos)
      have : 315 * q2 ^ a2 * 1 ≤ 315 * q2 ^ a2 * (q1 ^ a1 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) :=
        Nat.mul_le_mul_left _ this
      linarith
    omega
  have h315_lt : 315 < n := by have := C.h311; have := C.h12; omega
  have hq1_lt : q1 < n := by have := C.h12; omega
  rcases hitWithP_sound C.hq1 C.hq2 hp C.h311 C.h12 h2p h315_dvd hq1_dvd hq2_dvd h3p_dvd
    h315_lt hq1_lt hq2_lt h3p_lt h with ⟨T, hT, hTsum⟩
  exact C.hnotpp (pseudoperfect_of_sum_eq_delta C.hn_pos C.hab hT hTsum)

private lemma CandCtx.prefix_defic {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 m s : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    (hm_dvd : 315 * m ∣ n) (hm_lt : 315 * m < n) (hs_eq : sigma 1 (315 * m) = 624 * s) :
    104 * s < 105 * m := by
  have hpos : 0 < 315 * m := Nat.pos_of_dvd_of_pos hm_dvd C.hn_pos
  have hdef := (deficient_iff_sigma_lt_two_mul hpos).mp
    (C.hdef (315 * m) (Nat.mem_properDivisors.mpr ⟨hm_dvd, hm_lt⟩))
  rw [hs_eq] at hdef
  omega

private lemma nil_of_isEmpty {l : List ℕ} (h : l.isEmpty = true) : l = [] := by
  cases l with
  | nil => rfl
  | cons _ _ => cases h

private lemma coprime_prime_pow_of_lt {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hlt : a < b) (e1 e2 : ℕ) :
    (a ^ e1).Coprime (b ^ e2) :=
  ((ha.coprime_iff_not_dvd.mpr (fun h => by
    rcases hb.eq_one_or_self_of_dvd a h with h1 | h2
    · exact ha.ne_one h1
    · omega)).pow_left e1).pow_right e2

private lemma coprime_315_of_gt7 {q : ℕ} (hq : q.Prime) (h : 311 ≤ q) : (315 : ℕ).Coprime q := by
  apply (hq.coprime_iff_not_dvd.mpr _).symm
  intro hd
  have h315' : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
  rw [h315'] at hd
  rcases hq.dvd_mul.mp hd with h1 | h7
  · rcases hq.dvd_mul.mp h1 with h2 | h5
    · rcases hq.dvd_mul.mp h2 with h3 | h3
      · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h3; omega
    · have := Nat.le_of_dvd (by norm_num) h5; omega
  · have := Nat.le_of_dvd (by norm_num) h7; omega

private lemma checkQ5Pows_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {pmiss : List ℕ}
    (hδ_mem : sigma 1 n - 2 * n ∈ pmiss) :
    ∀ fuel k,
      checkQ5Pows (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4)
        (geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4)
        q5 pmiss fuel (q5 ^ k) (geomSum q5 k) = true →
      k ≤ a5 → 1 ≤ k → False := by
  intro fuel
  induction fuel with
  | zero => intro _ hchk _ _; simp [checkQ5Pows] at hchk
  | succ f ih =>
    intro k hchk hka hk1
    set m4 := q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4
    set s4 := geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4
    simp only [checkQ5Pows] at hchk
    have hq5_odd : q5 % 2 = 1 := by
      rcases C.hq5.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega
      · exact hodd
    have hq6_odd : q6 % 2 = 1 := by
      rcases C.hq6.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; have := C.h34; have := C.h45; have := C.h56; omega
      · exact hodd
    have hq6_ge : q5 + 2 ≤ q6 := by have := C.h56; omega
    by_cases hcap_cut : m4 * q5 ^ k * (q5 + 2) > M_CAP_M
    · have hle : m4 * q5 ^ k * (q5 + 2) ≤ m4 * q5 ^ a5 * q6 ^ a6 := by
        have h1 : q5 ^ k ≤ q5 ^ a5 := Nat.pow_le_pow_right C.hq5.pos hka
        have h2 : q5 + 2 ≤ q6 ^ a6 := le_trans hq6_ge (pow_ge_base C.ha6)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left m4 h1) h2
      have hcap' : m4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by simpa [m4, mul_assoc] using C.hcap
      omega
    · rw [if_neg hcap_cut] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hkeq : k = a5
      · subst hkeq
        set m5 := m4 * q5 ^ k
        set s5 := s4 * geomSum q5 k
        have hdef5 : 104 * s5 < 105 * m5 := by
          have hm5_dvd : 315 * m5 ∣ n := by
            rw [C.hn_eq]; exact ⟨q6 ^ a6, by simp only [m5, m4]; ring⟩
          have hm5_lt : 315 * m5 < n := by
            rw [C.hn_eq]
            have hq6_gt1 : 1 < q6 ^ a6 := by
              have := pow_ge_base C.ha6 (q := q6); have := C.hq6.one_lt; omega
            have hm5_pos : 0 < 315 * m5 := Nat.pos_of_dvd_of_pos hm5_dvd C.hn_pos
            have hmul := Nat.mul_lt_mul_of_pos_left hq6_gt1 hm5_pos
            have : 315 * m5 * q6 ^ a6 = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ k * q6 ^ a6 := by
              simp only [m5, m4]; ring
            omega
          have hsig5 : sigma 1 (315 * m5) = 624 * s5 := by
            have heq : 315 * m5 = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ k := by
              simp only [m5, m4]; ring
            rw [heq]
            have c1 : (315 : ℕ).Coprime (q1 ^ a1) := (coprime_315_of_gt7 C.hq1 C.h311).pow_right a1
            have c2 : (315 * q1 ^ a1).Coprime (q2 ^ a2) :=
              ((coprime_315_of_gt7 C.hq2 (by have := C.h311; have := C.h12; omega)).pow_right a2).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq2 C.h12 a1 a2)
            have c3 : (315 * q1 ^ a1 * q2 ^ a2).Coprime (q3 ^ a3) :=
              (((coprime_315_of_gt7 C.hq3 (by have := C.h311; have := C.h12; have := C.h23; omega)).pow_right a3).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq3 (by have := C.h12; have := C.h23; omega) a1 a3)).mul_left
                (coprime_prime_pow_of_lt C.hq2 C.hq3 C.h23 a2 a3)
            have c4 : (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3).Coprime (q4 ^ a4) :=
              ((((coprime_315_of_gt7 C.hq4 (by have := C.h311; have := C.h12; have := C.h23; have := C.h34; omega)).pow_right a4).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq4 (by have := C.h12; have := C.h23; have := C.h34; omega) a1 a4)).mul_left
                (coprime_prime_pow_of_lt C.hq2 C.hq4 (by have := C.h23; have := C.h34; omega) a2 a4)).mul_left
                (coprime_prime_pow_of_lt C.hq3 C.hq4 C.h34 a3 a4)
            have c5 : (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4).Coprime (q5 ^ k) :=
              (((((coprime_315_of_gt7 C.hq5 (by have := C.h311; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega)).pow_right k).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq5 (by have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega) a1 k)).mul_left
                (coprime_prime_pow_of_lt C.hq2 C.hq5 (by have := C.h23; have := C.h34; have := C.h45; omega) a2 k)).mul_left
                (coprime_prime_pow_of_lt C.hq3 C.hq5 (by have := C.h34; have := C.h45; omega) a3 k)).mul_left
                (coprime_prime_pow_of_lt C.hq4 C.hq5 C.h45 a4 k)
            rw [sigma_mul_of_coprime c5, sigma_mul_of_coprime c4, sigma_mul_of_coprime c3,
                sigma_mul_of_coprime c2, sigma_mul_of_coprime c1, sigma_315,
                sigma_prime_pow_eq_geomSum C.hq1, sigma_prime_pow_eq_geomSum C.hq2,
                sigma_prime_pow_eq_geomSum C.hq3, sigma_prime_pow_eq_geomSum C.hq4,
                sigma_prime_pow_eq_geomSum C.hq5]
            simp only [s5, s4]; ring
          exact C.prefix_defic hm5_dvd hm5_lt hsig5
        have hok := hchk.1
        rw [if_pos hdef5] at hok
        have hab5 : 105 * m5 * q6 ^ a6 < 104 * s5 * geomSum q6 a6 := by
          have h2n := C.h2n_lt
          rw [C.hsig_eq, C.hn_eq] at h2n
          have hL : 2 * (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ k * q6 ^ a6) =
              6 * (105 * m5 * q6 ^ a6) := by simp only [m5, m4]; ring
          have hR : 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 *
              geomSum q5 k * geomSum q6 a6 = 6 * (104 * s5 * geomSum q6 a6) := by
            simp only [s5, s4]; ring
          omega
        by_cases hab_cut : 104 * s5 * (q5 + 2) > 105 * m5 * (q5 + 1)
        · rw [if_pos hab_cut] at hok
          have hmem' : sigma 1 n - 2 * n ∈ filterMod357 s5 pmiss := by
            refine mem_filterMod357 hδ_mem ?_ ?_ rfl C.h2n_lt
            · rw [C.hn_eq]; exact ⟨m5 * q6 ^ a6, by simp only [m5, m4]; ring⟩
            · rw [C.hsig_eq]; exact ⟨geomSum q6 a6, by simp only [s5, s4]; ring⟩
          by_cases hempty : (filterMod357 s5 pmiss).isEmpty = true
          · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
          · rw [if_neg hempty] at hok
            have hδ_eq : 624 * s5 * geomSum q6 a6 = 630 * m5 * q6 ^ a6 + (sigma 1 n - 2 * n) := by
              have h2n := C.h2n_lt
              have h1 : 624 * s5 * geomSum q6 a6 = sigma 1 n := by
                rw [C.hsig_eq]; simp only [s5, s4]; ring
              have h2 : 630 * m5 * q6 ^ a6 = 2 * n := by
                rw [C.hn_eq]; simp only [m5, m4]; ring
              omega
            exact checkLeaf_sound hok hdef5 C.hq6
              (by have := C.h311; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega)
              hq5_odd C.h56 C.ha6
              (by simpa [m5, m4, mul_assoc] using C.hcap) hmem' (by have := C.hδ_mod12; omega) hδ_eq
        · exact abund_cut1 (b := q5 + 2) (by omega) hq6_ge
            (by have hsub : q5 + 2 - 1 = q5 + 1 := (by omega); rw [hsub]; exact le_of_not_gt hab_cut) hab5
      · have hnext := hchk.2
        have hp_eq : q5 ^ k * q5 = q5 ^ (k + 1) := (pow_succ q5 k).symm
        have hg_eq : geomSum q5 k * q5 + 1 = geomSum q5 (k + 1) := rfl
        rw [hp_eq, hg_eq] at hnext
        exact ih (k + 1) hnext (by omega) (by omega)

private lemma checkQ5_sound_lin {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss : List ℕ} (hδ_mem : sigma 1 n - 2 * n ∈ miss) :
    ∀ lo ps, SuffixComplete lo ps → lo ≤ q5 →
      scanLin (stepQ5 q1 q2 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4)
        (geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4) miss) ps = true → False := by
  intro lo ps
  induction ps generalizing lo with
  | nil => intro _ _ hchk; simp [scanLin] at hchk
  | cons p rest ih =>
    intro hsc hlo hchk
    set m4 := q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4
    set s4 := geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4
    simp only [scanLin, stepQ5] at hchk
    by_cases hp_le : p ≤ q5
    · by_cases hc1 : m4 * p * p > M_CAP_M
      · have hle : m4 * p * p ≤ m4 * q5 ^ a5 * q6 ^ a6 := by
          have h1 : p ≤ q5 ^ a5 := le_trans hp_le (pow_ge_base C.ha5)
          have h2 : p ≤ q6 ^ a6 := le_trans (le_trans hp_le (le_of_lt C.h56)) (pow_ge_base C.ha6)
          exact Nat.mul_le_mul (Nat.mul_le_mul_left m4 h1) h2
        have hcap' : m4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by simpa [m4, mul_assoc] using C.hcap
        omega
      · rw [if_neg hc1] at hchk
        by_cases hc2 : 104 * s4 * p * p ≤ 105 * m4 * (p - 1) * (p - 1)
        · have hab4 : 105 * m4 * (q5 ^ a5 * q6 ^ a6) < 104 * s4 * (geomSum q5 a5 * geomSum q6 a6) := by
            have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
            have hL : 2 * (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
                6 * (105 * m4 * (q5 ^ a5 * q6 ^ a6)) := by simp only [m4]; ring
            have hR : 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 *
                geomSum q5 a5 * geomSum q6 a6 = 6 * (104 * s4 * (geomSum q5 a5 * geomSum q6 a6)) := by
              simp only [s4]; ring
            omega
          exact abund_cut2 (hsc.2.1 p (List.mem_cons_self ..)).1 hp_le (le_trans hp_le (le_of_lt C.h56)) hc2 hab4
        · rw [if_neg hc2] at hchk
          cases hok : (if (miss.filter (fun x => !hitWithP q1 q2 p x)).isEmpty then true
              else checkQ5Pows m4 s4 p (miss.filter (fun x => !hitWithP q1 q2 p x)) 8 p (p + 1)) with
          | false => rw [hok] at hchk; cases hchk
          | true =>
            rw [hok] at hchk
            by_cases hpeq : p = q5
            · subst hpeq
              have hnhit : hitWithP q1 q2 p (sigma 1 n - 2 * n) = false :=
                C.not_hitWithP C.hq5 (by have := C.h23; have := C.h34; have := C.h45; omega)
                  ⟨q3 ^ a3 * q4 ^ a4 * p ^ (a5 - 1) * q6 ^ a6, by
                    have e5 : p * p ^ (a5 - 1) = p ^ a5 := by rw [← pow_succ']; congr 1; have := C.ha5; omega
                    calc q3 ^ a3 * q4 ^ a4 * p ^ a5 * q6 ^ a6
                        = p * (q3 ^ a3 * q4 ^ a4 * p ^ (a5 - 1) * q6 ^ a6) := by rw [← e5]; ring⟩
              have hmem' : sigma 1 n - 2 * n ∈ miss.filter (fun x => !hitWithP q1 q2 p x) := by
                rw [List.mem_filter]; exact ⟨hδ_mem, by rw [hnhit]; rfl⟩
              by_cases hempty : (miss.filter (fun x => !hitWithP q1 q2 p x)).isEmpty = true
              · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
              · rw [if_neg hempty] at hok
                exact checkQ5Pows_sound C hmem' 8 1 (by simpa [geomSum] using hok) C.ha5 le_rfl
            · by_cases hlo_p : lo ≤ p
              · exact ih (p + 1) (suffixComplete_tail hsc hlo_p) (by omega) hchk
              · exact ih lo (suffixComplete_cons_gt hsc (by omega)) hlo hchk
    · have hp_le2803 : p ≤ 2803 := (hsc.2.1 p (List.mem_cons_self ..)).2
      have hmem := hsc.2.2 q5 C.hq5 hlo (by omega)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · omega
      · have hlt := (List.pairwise_cons.mp hsc.1).1 q5 hrest
        omega

private lemma checkQ5_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss : List ℕ} (hδ_mem : sigma 1 n - 2 * n ∈ miss)
    (lo : ℕ) (ps : List ℕ) (hsc : SuffixComplete lo ps) (hlo : lo ≤ q5)
    (hchk : checkQ5 q1 q2 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4)
      (geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4) miss ps = true) : False :=
  checkQ5_sound_lin C hδ_mem lo ps hsc hlo (scanLin_of_scanFast _ 25 ps hchk)


private lemma checkQ4Pows_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {rest pmiss : List ℕ}
    (hsc : SuffixComplete (q4 + 1) rest)
    (hδ_mem : sigma 1 n - 2 * n ∈ pmiss) :
    ∀ fuel k,
      checkQ4Pows q1 q2 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3)
        (geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3)
        q4 rest pmiss fuel (q4 ^ k) (geomSum q4 k) = true →
      k ≤ a4 → 1 ≤ k → False := by
  intro fuel
  induction fuel with
  | zero => intro _ hchk _ _; simp [checkQ4Pows] at hchk
  | succ f ih =>
    intro k hchk hka hk1
    set m3 := q1 ^ a1 * q2 ^ a2 * q3 ^ a3
    set s3 := geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3
    simp only [checkQ4Pows] at hchk
    have hq4_odd : q4 % 2 = 1 := by
      rcases C.hq4.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; have := C.h34; omega
      · exact hodd
    have hq5_odd : q5 % 2 = 1 := by
      rcases C.hq5.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; have := C.h34; have := C.h45; omega
      · exact hodd
    have hq5_ge : q4 + 2 ≤ q5 := by have := C.h45; omega
    by_cases hcap_cut : m3 * q4 ^ k * (q4 + 2) * (q4 + 2) > M_CAP_M
    · have hle : m3 * q4 ^ k * (q4 + 2) * (q4 + 2) ≤ m3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
        have h1 : q4 ^ k ≤ q4 ^ a4 := Nat.pow_le_pow_right C.hq4.pos hka
        have h2 : q4 + 2 ≤ q5 ^ a5 := le_trans hq5_ge (pow_ge_base C.ha5)
        have h3 : q4 + 2 ≤ q6 ^ a6 := le_trans (le_trans hq5_ge (le_of_lt C.h56)) (pow_ge_base C.ha6)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 h1) h2) h3
      have hcap' : m3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by simpa [m3, mul_assoc] using C.hcap
      omega
    · rw [if_neg hcap_cut] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hkeq : k = a4
      · subst hkeq
        set m4 := m3 * q4 ^ k
        set s4 := s3 * geomSum q4 k
        have hdef4 : 104 * s4 < 105 * m4 := by
          have hm4_dvd : 315 * m4 ∣ n := by
            rw [C.hn_eq]; exact ⟨q5 ^ a5 * q6 ^ a6, by simp only [m4, m3]; ring⟩
          have hm4_lt : 315 * m4 < n := by
            rw [C.hn_eq]
            have hgt1 : 1 < q5 ^ a5 * q6 ^ a6 := by
              have h1 : 1 < q5 ^ a5 := lt_of_lt_of_le C.hq5.one_lt (pow_ge_base C.ha5)
              exact lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq6.pos))
            have hpos : 0 < 315 * m4 := Nat.pos_of_dvd_of_pos hm4_dvd C.hn_pos
            have hmul := Nat.mul_lt_mul_of_pos_left hgt1 hpos
            have : 315 * m4 * (q5 ^ a5 * q6 ^ a6) = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ k * q5 ^ a5 * q6 ^ a6 := by
              simp only [m4, m3]; ring
            omega
          have hsig4 : sigma 1 (315 * m4) = 624 * s4 := by
            have heq : 315 * m4 = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ k := by
              simp only [m4, m3]; ring
            rw [heq]
            have c1 : (315 : ℕ).Coprime (q1 ^ a1) := (coprime_315_of_gt7 C.hq1 C.h311).pow_right a1
            have c2 : (315 * q1 ^ a1).Coprime (q2 ^ a2) :=
              ((coprime_315_of_gt7 C.hq2 (by have := C.h311; have := C.h12; omega)).pow_right a2).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq2 C.h12 a1 a2)
            have c3 : (315 * q1 ^ a1 * q2 ^ a2).Coprime (q3 ^ a3) :=
              (((coprime_315_of_gt7 C.hq3 (by have := C.h311; have := C.h12; have := C.h23; omega)).pow_right a3).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq3 (by have := C.h12; have := C.h23; omega) a1 a3)).mul_left
                (coprime_prime_pow_of_lt C.hq2 C.hq3 C.h23 a2 a3)
            have c4 : (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3).Coprime (q4 ^ k) :=
              ((((coprime_315_of_gt7 C.hq4 (by have := C.h311; have := C.h12; have := C.h23; have := C.h34; omega)).pow_right k).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq4 (by have := C.h12; have := C.h23; have := C.h34; omega) a1 k)).mul_left
                (coprime_prime_pow_of_lt C.hq2 C.hq4 (by have := C.h23; have := C.h34; omega) a2 k)).mul_left
                (coprime_prime_pow_of_lt C.hq3 C.hq4 C.h34 a3 k)
            rw [sigma_mul_of_coprime c4, sigma_mul_of_coprime c3, sigma_mul_of_coprime c2,
                sigma_mul_of_coprime c1, sigma_315,
                sigma_prime_pow_eq_geomSum C.hq1, sigma_prime_pow_eq_geomSum C.hq2,
                sigma_prime_pow_eq_geomSum C.hq3, sigma_prime_pow_eq_geomSum C.hq4]
            simp only [s4, s3]; ring
          exact C.prefix_defic hm4_dvd hm4_lt hsig4
        have hok := hchk.1
        rw [if_pos hdef4] at hok
        have hab4 : 105 * m4 * (q5 ^ a5 * q6 ^ a6) < 104 * s4 * (geomSum q5 a5 * geomSum q6 a6) := by
          have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
          have hL : 2 * (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ k * q5 ^ a5 * q6 ^ a6) =
              6 * (105 * m4 * (q5 ^ a5 * q6 ^ a6)) := by simp only [m4, m3]; ring
          have hR : 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 k *
              geomSum q5 a5 * geomSum q6 a6 = 6 * (104 * s4 * (geomSum q5 a5 * geomSum q6 a6)) := by
            simp only [s4, s3]; ring
          omega
        by_cases hab_cut : 104 * s4 * (q4 + 2) * (q4 + 2) > 105 * m4 * (q4 + 1) * (q4 + 1)
        · rw [if_pos hab_cut] at hok
          have hmem' : sigma 1 n - 2 * n ∈ filterMod357 s4 pmiss := by
            refine mem_filterMod357 hδ_mem ?_ ?_ rfl C.h2n_lt
            · rw [C.hn_eq]; exact ⟨m4 * q5 ^ a5 * q6 ^ a6, by simp only [m4, m3]; ring⟩
            · rw [C.hsig_eq]; exact ⟨geomSum q5 a5 * geomSum q6 a6, by simp only [s4, s3]; ring⟩
          by_cases hempty : (filterMod357 s4 pmiss).isEmpty = true
          · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
          · rw [if_neg hempty] at hok
            exact checkQ5_sound C hmem' (q4 + 1) rest hsc (by have := C.h45; omega) hok
        · exact abund_cut2 (b := q4 + 2) (by omega) hq5_ge (le_trans hq5_ge (le_of_lt C.h56))
            (by have hsub : q4 + 2 - 1 = q4 + 1 := (by omega); rw [hsub]; exact le_of_not_gt hab_cut) hab4
      · have hnext := hchk.2
        rw [(pow_succ q4 k).symm] at hnext
        exact ih (k + 1) hnext (by omega) (by omega)

private lemma checkQ4_sound_lin {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss : List ℕ} (hδ_mem : sigma 1 n - 2 * n ∈ miss) :
    ∀ lo ps, SuffixComplete lo ps → lo ≤ q4 →
      scanLin (stepQ4 q1 q2 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3)
        (geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3) miss) ps = true → False := by
  intro lo ps
  induction ps generalizing lo with
  | nil => intro _ _ hchk; simp [scanLin] at hchk
  | cons p rest ih =>
    intro hsc hlo hchk
    set m3 := q1 ^ a1 * q2 ^ a2 * q3 ^ a3
    set s3 := geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3
    simp only [scanLin, stepQ4] at hchk
    by_cases hp_le : p ≤ q4
    · by_cases hc1 : m3 * p * p * p > M_CAP_M
      · have hle : m3 * p * p * p ≤ m3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
          have h1 : p ≤ q4 ^ a4 := le_trans hp_le (pow_ge_base C.ha4)
          have h2 : p ≤ q5 ^ a5 := le_trans (le_trans hp_le (le_of_lt C.h45)) (pow_ge_base C.ha5)
          have h3 : p ≤ q6 ^ a6 := le_trans (le_trans hp_le (lt_trans C.h45 C.h56).le) (pow_ge_base C.ha6)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m3 h1) h2) h3
        have hcap' : m3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by simpa [m3, mul_assoc] using C.hcap
        omega
      · rw [if_neg hc1] at hchk
        by_cases hc2 : 104 * s3 * p * p * p ≤ 105 * m3 * (p - 1) * (p - 1) * (p - 1)
        · have hab3 : 105 * m3 * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
              104 * s3 * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by
            have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
            have hL : 2 * (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
                6 * (105 * m3 * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6)) := by simp only [m3]; ring
            have hR : 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 *
                geomSum q5 a5 * geomSum q6 a6 = 6 * (104 * s3 * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) := by
              simp only [s3]; ring
            omega
          exact abund_cut3 (hsc.2.1 p (List.mem_cons_self ..)).1 hp_le
            (le_trans hp_le (le_of_lt C.h45)) (le_trans hp_le (lt_trans C.h45 C.h56).le) hc2 hab3
        · rw [if_neg hc2] at hchk
          cases hok : (if (miss.filter (fun x => !hitWithP q1 q2 p x)).isEmpty then true
              else checkQ4Pows q1 q2 m3 s3 p rest (miss.filter (fun x => !hitWithP q1 q2 p x)) 8 p (p + 1)) with
          | false => rw [hok] at hchk; cases hchk
          | true =>
            rw [hok] at hchk
            by_cases hpeq : p = q4
            · subst hpeq
              have hnhit : hitWithP q1 q2 p (sigma 1 n - 2 * n) = false :=
                C.not_hitWithP C.hq4 (by have := C.h23; have := C.h34; omega)
                  ⟨q3 ^ a3 * p ^ (a4 - 1) * q5 ^ a5 * q6 ^ a6, by
                    have e4 : p * p ^ (a4 - 1) = p ^ a4 := by rw [← pow_succ']; congr 1; have := C.ha4; omega
                    calc q3 ^ a3 * p ^ a4 * q5 ^ a5 * q6 ^ a6
                        = p * (q3 ^ a3 * p ^ (a4 - 1) * q5 ^ a5 * q6 ^ a6) := by rw [← e4]; ring⟩
              have hmem' : sigma 1 n - 2 * n ∈ miss.filter (fun x => !hitWithP q1 q2 p x) := by
                rw [List.mem_filter]; exact ⟨hδ_mem, by rw [hnhit]; rfl⟩
              by_cases hempty : (miss.filter (fun x => !hitWithP q1 q2 p x)).isEmpty = true
              · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
              · rw [if_neg hempty] at hok
                exact checkQ4Pows_sound C (suffixComplete_tail hsc hlo) hmem' 8 1 (by simpa [geomSum] using hok) C.ha4 le_rfl
            · by_cases hlo_p : lo ≤ p
              · exact ih (p + 1) (suffixComplete_tail hsc hlo_p) (by omega) hchk
              · exact ih lo (suffixComplete_cons_gt hsc (by omega)) hlo hchk
    · have hp_le2803 : p ≤ 2803 := (hsc.2.1 p (List.mem_cons_self ..)).2
      have hmem := hsc.2.2 q4 C.hq4 hlo (by omega)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · omega
      · have hlt := (List.pairwise_cons.mp hsc.1).1 q4 hrest; omega

private lemma checkQ4_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss : List ℕ} (hδ_mem : sigma 1 n - 2 * n ∈ miss)
    (lo : ℕ) (ps : List ℕ) (hsc : SuffixComplete lo ps) (hlo : lo ≤ q4)
    (hchk : checkQ4 q1 q2 (q1 ^ a1 * q2 ^ a2 * q3 ^ a3)
      (geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3) miss ps = true) : False :=
  checkQ4_sound_lin C hδ_mem lo ps hsc hlo (scanLin_of_scanFast _ 25 ps hchk)

private lemma checkQ3Pows_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {rest pmiss : List ℕ}
    (hsc : SuffixComplete (q3 + 1) rest)
    (hδ_mem : sigma 1 n - 2 * n ∈ pmiss) :
    ∀ fuel k,
      checkQ3Pows q1 q2 (q1 ^ a1 * q2 ^ a2) (geomSum q1 a1 * geomSum q2 a2)
        q3 rest pmiss fuel (q3 ^ k) (geomSum q3 k) = true →
      k ≤ a3 → 1 ≤ k → False := by
  intro fuel
  induction fuel with
  | zero => intro _ hchk _ _; simp [checkQ3Pows] at hchk
  | succ f ih =>
    intro k hchk hka hk1
    set m2 := q1 ^ a1 * q2 ^ a2
    set s2 := geomSum q1 a1 * geomSum q2 a2
    simp only [checkQ3Pows] at hchk
    have hq3_odd : q3 % 2 = 1 := by
      rcases C.hq3.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; omega
      · exact hodd
    have hq4_odd : q4 % 2 = 1 := by
      rcases C.hq4.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; have := C.h34; omega
      · exact hodd
    have hq4_ge : q3 + 2 ≤ q4 := by have := C.h34; omega
    by_cases hcap_cut : m2 * q3 ^ k * (q3 + 2) * (q3 + 2) * (q3 + 2) > M_CAP_M
    · have hle : m2 * q3 ^ k * (q3 + 2) * (q3 + 2) * (q3 + 2) ≤ m2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
        have h1 : q3 ^ k ≤ q3 ^ a3 := Nat.pow_le_pow_right C.hq3.pos hka
        have h2 : q3 + 2 ≤ q4 ^ a4 := le_trans hq4_ge (pow_ge_base C.ha4)
        have h3 : q3 + 2 ≤ q5 ^ a5 := le_trans (le_trans hq4_ge (le_of_lt C.h45)) (pow_ge_base C.ha5)
        have h4 : q3 + 2 ≤ q6 ^ a6 := le_trans (le_trans hq4_ge (lt_trans C.h45 C.h56).le) (pow_ge_base C.ha6)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m2 h1) h2) h3) h4
      have hcap' : m2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by simpa [m2, mul_assoc] using C.hcap
      omega
    · rw [if_neg hcap_cut] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hkeq : k = a3
      · subst hkeq
        set m3 := m2 * q3 ^ k
        set s3 := s2 * geomSum q3 k
        have hdef3 : 104 * s3 < 105 * m3 := by
          have hm3_dvd : 315 * m3 ∣ n := by
            rw [C.hn_eq]; exact ⟨q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by simp only [m3, m2]; ring⟩
          have hm3_lt : 315 * m3 < n := by
            rw [C.hn_eq]
            have hgt1 : 1 < q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
              have h1 : 1 < q4 ^ a4 := lt_of_lt_of_le C.hq4.one_lt (pow_ge_base C.ha4)
              have h45 : 1 < q4 ^ a4 * q5 ^ a5 :=
                lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq5.pos))
              exact lt_of_lt_of_le h45 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq6.pos))
            have hpos : 0 < 315 * m3 := Nat.pos_of_dvd_of_pos hm3_dvd C.hn_pos
            have hmul := Nat.mul_lt_mul_of_pos_left hgt1 hpos
            have : 315 * m3 * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ k * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
              simp only [m3, m2]; ring
            omega
          have hsig3 : sigma 1 (315 * m3) = 624 * s3 := by
            have heq : 315 * m3 = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ k := by simp only [m3, m2]; ring
            rw [heq]
            have c1 : (315 : ℕ).Coprime (q1 ^ a1) := (coprime_315_of_gt7 C.hq1 C.h311).pow_right a1
            have c2 : (315 * q1 ^ a1).Coprime (q2 ^ a2) :=
              ((coprime_315_of_gt7 C.hq2 (by have := C.h311; have := C.h12; omega)).pow_right a2).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq2 C.h12 a1 a2)
            have c3 : (315 * q1 ^ a1 * q2 ^ a2).Coprime (q3 ^ k) :=
              (((coprime_315_of_gt7 C.hq3 (by have := C.h311; have := C.h12; have := C.h23; omega)).pow_right k).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq3 (by have := C.h12; have := C.h23; omega) a1 k)).mul_left
                (coprime_prime_pow_of_lt C.hq2 C.hq3 C.h23 a2 k)
            rw [sigma_mul_of_coprime c3, sigma_mul_of_coprime c2, sigma_mul_of_coprime c1, sigma_315,
                sigma_prime_pow_eq_geomSum C.hq1, sigma_prime_pow_eq_geomSum C.hq2,
                sigma_prime_pow_eq_geomSum C.hq3]
            simp only [s3, s2]; ring
          exact C.prefix_defic hm3_dvd hm3_lt hsig3
        have hok := hchk.1
        rw [if_pos hdef3] at hok
        have hab3 : 105 * m3 * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
            104 * s3 * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by
          have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
          have hL : 2 * (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ k * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
              6 * (105 * m3 * (q4 ^ a4 * q5 ^ a5 * q6 ^ a6)) := by simp only [m3, m2]; ring
          have hR : 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 k * geomSum q4 a4 *
              geomSum q5 a5 * geomSum q6 a6 = 6 * (104 * s3 * (geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) := by
            simp only [s3, s2]; ring
          omega
        by_cases hab_cut : 104 * s3 * (q3 + 2) * (q3 + 2) * (q3 + 2) > 105 * m3 * (q3 + 1) * (q3 + 1) * (q3 + 1)
        · rw [if_pos hab_cut] at hok
          have hmem' : sigma 1 n - 2 * n ∈ filterMod357 s3 pmiss := by
            refine mem_filterMod357 hδ_mem ?_ ?_ rfl C.h2n_lt
            · rw [C.hn_eq]; exact ⟨m3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by simp only [m3, m2]; ring⟩
            · rw [C.hsig_eq]; exact ⟨geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6, by simp only [s3, s2]; ring⟩
          by_cases hempty : (filterMod357 s3 pmiss).isEmpty = true
          · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
          · rw [if_neg hempty] at hok
            exact checkQ4_sound C hmem' (q3 + 1) rest hsc (by have := C.h34; omega) hok
        · exact abund_cut3 (b := q3 + 2) (by omega) hq4_ge
            (le_trans hq4_ge (le_of_lt C.h45)) (le_trans hq4_ge (lt_trans C.h45 C.h56).le)
            (by have hsub : q3 + 2 - 1 = q3 + 1 := (by omega); rw [hsub]; exact le_of_not_gt hab_cut) hab3
      · have hnext := hchk.2
        rw [(pow_succ q3 k).symm] at hnext
        exact ih (k + 1) hnext (by omega) (by omega)

private lemma checkQ3_sound_lin {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss : List ℕ} (hδ_mem : sigma 1 n - 2 * n ∈ miss) :
    ∀ lo ps, SuffixComplete lo ps → lo ≤ q3 →
      scanLin (stepQ3 q1 q2 (q1 ^ a1 * q2 ^ a2) (geomSum q1 a1 * geomSum q2 a2) miss) ps = true → False := by
  intro lo ps
  induction ps generalizing lo with
  | nil => intro _ _ hchk; simp [scanLin] at hchk
  | cons p rest ih =>
    intro hsc hlo hchk
    set m2 := q1 ^ a1 * q2 ^ a2
    set s2 := geomSum q1 a1 * geomSum q2 a2
    simp only [scanLin, stepQ3] at hchk
    by_cases hp_le : p ≤ q3
    · by_cases hc1 : m2 * p * p * p * p > M_CAP_M
      · have hle : m2 * p * p * p * p ≤ m2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
          have h1 : p ≤ q3 ^ a3 := le_trans hp_le (pow_ge_base C.ha3)
          have h2 : p ≤ q4 ^ a4 := le_trans (le_trans hp_le (le_of_lt C.h34)) (pow_ge_base C.ha4)
          have h3 : p ≤ q5 ^ a5 := le_trans (le_trans hp_le (lt_trans C.h34 C.h45).le) (pow_ge_base C.ha5)
          have h4 : p ≤ q6 ^ a6 := le_trans (le_trans hp_le (lt_trans (lt_trans C.h34 C.h45) C.h56).le) (pow_ge_base C.ha6)
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left m2 h1) h2) h3) h4
        have hcap' : m2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by simpa [m2, mul_assoc] using C.hcap
        omega
      · rw [if_neg hc1] at hchk
        by_cases hc2 : 104 * s2 * p * p * p * p ≤ 105 * m2 * (p - 1) * (p - 1) * (p - 1) * (p - 1)
        · have hab2 : 105 * m2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
              104 * s2 * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by
            have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
            have hL : 2 * (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
                6 * (105 * m2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)) := by simp only [m2]; ring
            have hR : 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 *
                geomSum q5 a5 * geomSum q6 a6 =
                6 * (104 * s2 * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) := by
              simp only [s2]; ring
            omega
          exact abund_cut4 (hsc.2.1 p (List.mem_cons_self ..)).1 hp_le
            (le_trans hp_le (le_of_lt C.h34)) (le_trans hp_le (lt_trans C.h34 C.h45).le)
            (le_trans hp_le (lt_trans (lt_trans C.h34 C.h45) C.h56).le) hc2 hab2
        · rw [if_neg hc2] at hchk
          cases hok : (if (miss.filter (fun x => !hitWithP q1 q2 p x)).isEmpty then true
              else checkQ3Pows q1 q2 m2 s2 p rest (miss.filter (fun x => !hitWithP q1 q2 p x)) 8 p (p + 1)) with
          | false => rw [hok] at hchk; cases hchk
          | true =>
            rw [hok] at hchk
            by_cases hpeq : p = q3
            · subst hpeq
              have hnhit : hitWithP q1 q2 p (sigma 1 n - 2 * n) = false :=
                C.not_hitWithP C.hq3 C.h23
                  ⟨p ^ (a3 - 1) * q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by
                    have e3 : p * p ^ (a3 - 1) = p ^ a3 := by rw [← pow_succ']; congr 1; have := C.ha3; omega
                    calc p ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6
                        = p * (p ^ (a3 - 1) * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) := by rw [← e3]; ring⟩
              have hmem' : sigma 1 n - 2 * n ∈ miss.filter (fun x => !hitWithP q1 q2 p x) := by
                rw [List.mem_filter]; exact ⟨hδ_mem, by rw [hnhit]; rfl⟩
              by_cases hempty : (miss.filter (fun x => !hitWithP q1 q2 p x)).isEmpty = true
              · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
              · rw [if_neg hempty] at hok
                exact checkQ3Pows_sound C (suffixComplete_tail hsc hlo) hmem' 8 1 (by simpa [geomSum] using hok) C.ha3 le_rfl
            · by_cases hlo_p : lo ≤ p
              · exact ih (p + 1) (suffixComplete_tail hsc hlo_p) (by omega) hchk
              · exact ih lo (suffixComplete_cons_gt hsc (by omega)) hlo hchk
    · have hp_le2803 : p ≤ 2803 := (hsc.2.1 p (List.mem_cons_self ..)).2
      have hmem := hsc.2.2 q3 C.hq3 hlo (by omega)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · omega
      · have hlt := (List.pairwise_cons.mp hsc.1).1 q3 hrest; omega

private lemma checkQ3_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss : List ℕ} (hδ_mem : sigma 1 n - 2 * n ∈ miss)
    (lo : ℕ) (ps : List ℕ) (hsc : SuffixComplete lo ps) (hlo : lo ≤ q3)
    (hchk : checkQ3 q1 q2 (q1 ^ a1 * q2 ^ a2) (geomSum q1 a1 * geomSum q2 a2) miss ps = true) : False :=
  checkQ3_sound_lin C hδ_mem lo ps hsc hlo (scanLin_of_scanFast _ 25 ps hchk)

private lemma checkQ2Pows_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {rest2 miss2 : List ℕ}
    (hsc : SuffixComplete (q2 + 1) rest2)
    (hδ_mem : sigma 1 n - 2 * n ∈ miss2) :
    ∀ fuel k,
      checkQ2Pows q1 q2 (q1 ^ a1) (geomSum q1 a1) rest2 miss2 fuel (q2 ^ k) (geomSum q2 k) = true →
      k ≤ a2 → 1 ≤ k → False := by
  intro fuel
  induction fuel with
  | zero => intro _ hchk _ _; simp [checkQ2Pows] at hchk
  | succ f ih =>
    intro k hchk hka hk1
    simp only [checkQ2Pows] at hchk
    have hq2_odd : q2 % 2 = 1 := by
      rcases C.hq2.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; omega
      · exact hodd
    have hq3_odd : q3 % 2 = 1 := by
      rcases C.hq3.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; have := C.h23; omega
      · exact hodd
    have hq3_ge : q2 + 2 ≤ q3 := by have := C.h23; omega
    by_cases hcap_cut : q1 ^ a1 * q2 ^ k * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) > M_CAP_M
    · have hle : q1 ^ a1 * q2 ^ k * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) ≤
          q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
        have h1 : q2 ^ k ≤ q2 ^ a2 := Nat.pow_le_pow_right C.hq2.pos hka
        have h2 : q2 + 2 ≤ q3 ^ a3 := le_trans hq3_ge (pow_ge_base C.ha3)
        have h3 : q2 + 2 ≤ q4 ^ a4 := le_trans (le_trans hq3_ge (le_of_lt C.h34)) (pow_ge_base C.ha4)
        have h4 : q2 + 2 ≤ q5 ^ a5 := le_trans (le_trans hq3_ge (lt_trans C.h34 C.h45).le) (pow_ge_base C.ha5)
        have h5 : q2 + 2 ≤ q6 ^ a6 := le_trans (le_trans hq3_ge (lt_trans (lt_trans C.h34 C.h45) C.h56).le) (pow_ge_base C.ha6)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul_left (q1 ^ a1) h1) h2) h3) h4) h5
      have hcap' := C.hcap
      omega
    · rw [if_neg hcap_cut] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hkeq : k = a2
      · subst hkeq
        set m2 := q1 ^ a1 * q2 ^ k
        set s2 := geomSum q1 a1 * geomSum q2 k
        have hdef2 : 104 * s2 < 105 * m2 := by
          have hm2_dvd : 315 * m2 ∣ n := by
            rw [C.hn_eq]; exact ⟨q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by simp only [m2]; ring⟩
          have hm2_lt : 315 * m2 < n := by
            rw [C.hn_eq]
            have hgt1 : 1 < q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
              have h1 : 1 < q3 ^ a3 := lt_of_lt_of_le C.hq3.one_lt (pow_ge_base C.ha3)
              have h34 : 1 < q3 ^ a3 * q4 ^ a4 :=
                lt_of_lt_of_le h1 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq4.pos))
              have h345 : 1 < q3 ^ a3 * q4 ^ a4 * q5 ^ a5 :=
                lt_of_lt_of_le h34 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq5.pos))
              exact lt_of_lt_of_le h345 (Nat.le_mul_of_pos_right _ (Nat.pow_pos C.hq6.pos))
            have hpos : 0 < 315 * m2 := Nat.pos_of_dvd_of_pos hm2_dvd C.hn_pos
            have hmul := Nat.mul_lt_mul_of_pos_left hgt1 hpos
            have : 315 * m2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
                315 * q1 ^ a1 * q2 ^ k * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by simp only [m2]; ring
            omega
          have hsig2 : sigma 1 (315 * m2) = 624 * s2 := by
            have heq : 315 * m2 = 315 * q1 ^ a1 * q2 ^ k := by simp only [m2]; ring
            rw [heq]
            have c1 : (315 : ℕ).Coprime (q1 ^ a1) := (coprime_315_of_gt7 C.hq1 C.h311).pow_right a1
            have c2 : (315 * q1 ^ a1).Coprime (q2 ^ k) :=
              ((coprime_315_of_gt7 C.hq2 (by have := C.h311; have := C.h12; omega)).pow_right k).mul_left
                (coprime_prime_pow_of_lt C.hq1 C.hq2 C.h12 a1 k)
            rw [sigma_mul_of_coprime c2, sigma_mul_of_coprime c1, sigma_315,
                sigma_prime_pow_eq_geomSum C.hq1, sigma_prime_pow_eq_geomSum C.hq2]
            simp only [s2]; ring
          exact C.prefix_defic hm2_dvd hm2_lt hsig2
        have hok := hchk.1
        rw [if_pos hdef2] at hok
        have hab2 : 105 * m2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
            104 * s2 * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by
          have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
          have hL : 2 * (315 * q1 ^ a1 * q2 ^ k * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
              6 * (105 * m2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)) := by simp only [m2]; ring
          have hR : 624 * geomSum q1 a1 * geomSum q2 k * geomSum q3 a3 * geomSum q4 a4 *
              geomSum q5 a5 * geomSum q6 a6 =
              6 * (104 * s2 * (geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) := by
            simp only [s2]; ring
          omega
        by_cases hab_cut : 104 * s2 * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) >
            105 * m2 * (q2 + 1) * (q2 + 1) * (q2 + 1) * (q2 + 1)
        · rw [if_pos hab_cut] at hok
          have hmem' : sigma 1 n - 2 * n ∈ filterMod357 s2 miss2 := by
            refine mem_filterMod357 hδ_mem ?_ ?_ rfl C.h2n_lt
            · rw [C.hn_eq]; exact ⟨m2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6, by simp only [m2]; ring⟩
            · rw [C.hsig_eq]; exact ⟨geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6, by simp only [s2]; ring⟩
          by_cases hempty : (filterMod357 s2 miss2).isEmpty = true
          · rw [nil_of_isEmpty hempty] at hmem'; exact List.not_mem_nil hmem'
          · rw [if_neg hempty] at hok
            exact checkQ3_sound C hmem' (q2 + 1) rest2 hsc (by have := C.h23; omega) hok
        · exact abund_cut4 (b := q2 + 2) (by omega) hq3_ge
            (le_trans hq3_ge (le_of_lt C.h34)) (le_trans hq3_ge (lt_trans C.h34 C.h45).le)
            (le_trans hq3_ge (lt_trans (lt_trans C.h34 C.h45) C.h56).le)
            (by have hsub : q2 + 2 - 1 = q2 + 1 := (by omega); rw [hsub]; exact le_of_not_gt hab_cut) hab2
      · have hnext := hchk.2
        rw [(pow_succ q2 k).symm] at hnext
        exact ih (k + 1) hnext (by omega) (by omega)

private lemma checkQ1PowsForQ2_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {rest2 miss2 : List ℕ}
    (hsc : SuffixComplete (q2 + 1) rest2)
    (hδ_mem : sigma 1 n - 2 * n ∈ miss2) :
    ∀ fuel k,
      checkQ1PowsForQ2 q1 q2 rest2 miss2 fuel (q1 ^ k) (geomSum q1 k) = true →
      k ≤ a1 → 1 ≤ k → False := by
  intro fuel
  induction fuel with
  | zero => intro _ hchk _ _; simp [checkQ1PowsForQ2] at hchk
  | succ f ih =>
    intro k hchk hka hk1
    simp only [checkQ1PowsForQ2] at hchk
    have hq1_odd : q1 % 2 = 1 := by
      rcases C.hq1.eq_two_or_odd with h2 | hodd
      · have := C.h311; omega
      · exact hodd
    have hq2_odd : q2 % 2 = 1 := by
      rcases C.hq2.eq_two_or_odd with h2 | hodd
      · have := C.h311; have := C.h12; omega
      · exact hodd
    have hq2_ge : q1 + 2 ≤ q2 := by have := C.h12; omega
    by_cases hcap_cut : q1 ^ k * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) > M_CAP_M
    · have hle : q1 ^ k * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) ≤
          q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
        have h1 : q1 ^ k ≤ q1 ^ a1 := Nat.pow_le_pow_right C.hq1.pos hka
        have h2 : q1 + 2 ≤ q2 ^ a2 := le_trans hq2_ge (pow_ge_base C.ha2)
        have h3 : q1 + 2 ≤ q3 ^ a3 := le_trans (le_trans hq2_ge (le_of_lt C.h23)) (pow_ge_base C.ha3)
        have h4 : q1 + 2 ≤ q4 ^ a4 := le_trans (le_trans hq2_ge (lt_trans C.h23 C.h34).le) (pow_ge_base C.ha4)
        have h5 : q1 + 2 ≤ q5 ^ a5 := le_trans (le_trans hq2_ge (lt_trans (lt_trans C.h23 C.h34) C.h45).le) (pow_ge_base C.ha5)
        have h6 : q1 + 2 ≤ q6 ^ a6 := le_trans (le_trans hq2_ge (lt_trans (lt_trans (lt_trans C.h23 C.h34) C.h45) C.h56).le) (pow_ge_base C.ha6)
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
          (Nat.mul_le_mul h1 h2) h3) h4) h5) h6
      have hcap' := C.hcap; omega
    · rw [if_neg hcap_cut] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hkeq : k = a1
      · subst hkeq
        have hok := hchk.1
        have hq2_cap : q1 ^ k * q2 * q2 * q2 * q2 * q2 ≤ M_CAP_M := by
          have hle : q1 ^ k * q2 * q2 * q2 * q2 * q2 ≤
              q1 ^ k * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
            have h2 : q2 ≤ q2 ^ a2 := pow_ge_base C.ha2
            have h3 : q2 ≤ q3 ^ a3 := le_trans (le_of_lt C.h23) (pow_ge_base C.ha3)
            have h4 : q2 ≤ q4 ^ a4 := le_trans (lt_trans C.h23 C.h34).le (pow_ge_base C.ha4)
            have h5 : q2 ≤ q5 ^ a5 := le_trans (lt_trans (lt_trans C.h23 C.h34) C.h45).le (pow_ge_base C.ha5)
            have h6 : q2 ≤ q6 ^ a6 := le_trans (lt_trans (lt_trans (lt_trans C.h23 C.h34) C.h45) C.h56).le (pow_ge_base C.ha6)
            exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
              (Nat.mul_le_mul_left (q1 ^ k) h2) h3) h4) h5) h6
          exact le_trans hle C.hcap
        have hab1 : 105 * q1 ^ k * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) <
            104 * geomSum q1 k * (geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6) := by
          have h2n := C.h2n_lt; rw [C.hsig_eq, C.hn_eq] at h2n
          have hL : 2 * (315 * q1 ^ k * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
              6 * (105 * q1 ^ k * (q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)) := by ring
          have hR : 624 * geomSum q1 k * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 *
              geomSum q5 a5 * geomSum q6 a6 =
              6 * (104 * geomSum q1 k * (geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)) := by ring
          omega
        have hq2_ab : 105 * q1 ^ k * (q2 - 1) * (q2 - 1) * (q2 - 1) * (q2 - 1) * (q2 - 1) <
            104 * geomSum q1 k * q2 * q2 * q2 * q2 * q2 := by
          by_contra hcut; push Not at hcut
          exact abund_cut5 (b := q2) (by have := C.h311; have := C.h12; omega) le_rfl
            (le_of_lt C.h23) (lt_trans C.h23 C.h34).le
            (lt_trans (lt_trans C.h23 C.h34) C.h45).le
            (lt_trans (lt_trans (lt_trans C.h23 C.h34) C.h45) C.h56).le hcut hab1
        split_ifs at hok with hc
        · exact checkQ2Pows_sound C hsc hδ_mem 8 1 (by simpa [geomSum] using hok) C.ha2 le_rfl
        · exact hc ⟨decide_eq_true hq2_cap, decide_eq_true hq2_ab⟩
      · have hnext := hchk.2
        rw [(pow_succ q1 k).symm] at hnext
        exact ih (k + 1) hnext (by omega) (by omega)

private lemma checkQ2Pair_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss1 rest2 : List ℕ} (hsc : SuffixComplete (q2 + 1) rest2)
    (hδ_mem : sigma 1 n - 2 * n ∈ getMiss2From q1 q2 miss1)
    (hchk : checkQ2Pair q1 q2 miss1 rest2 = true) : False := by
  unfold checkQ2Pair at hchk
  dsimp only at hchk
  by_cases hempty : (getMiss2From q1 q2 miss1).isEmpty = true
  · rw [nil_of_isEmpty hempty] at hδ_mem; exact List.not_mem_nil hδ_mem
  · rw [if_neg hempty] at hchk
    exact checkQ1PowsForQ2_sound C hsc hδ_mem 8 1 (by simpa [geomSum] using hchk) C.ha1 le_rfl

private lemma checkQ2List_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    {miss1 : List ℕ}
    (hq2_hi : q2 ≤ 788) (hδ_mem : sigma 1 n - 2 * n ∈ getMiss2From q1 q2 miss1) :
    ∀ lo ps, SuffixComplete lo ps → lo ≤ q2 → checkQ2List q1 miss1 ps = true → False := by
  intro lo ps
  induction ps generalizing lo with
  | nil =>
    intro hsc hlo _
    have hmem := hsc.2.2 q2 C.hq2 hlo (by omega)
    exact List.not_mem_nil hmem
  | cons p rest ih =>
    intro hsc hlo hchk
    simp only [checkQ2List] at hchk
    by_cases hp_gt : p > 788
    · have hmem := hsc.2.2 q2 C.hq2 hlo (by omega)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · omega
      · have hlt := (List.pairwise_cons.mp hsc.1).1 q2 hrest; omega
    · rw [if_neg hp_gt] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hpeq : p = q2
      · subst hpeq
        exact checkQ2Pair_sound C (suffixComplete_tail hsc hlo) hδ_mem hchk.1
      · by_cases hlt : p < q2
        · by_cases hlo_p : lo ≤ p
          · exact ih (p + 1) (suffixComplete_tail hsc hlo_p) (by omega) hchk.2
          · exact ih lo (suffixComplete_cons_gt hsc (by omega)) hlo hchk.2
        · have hmem := hsc.2.2 q2 C.hq2 hlo (by omega)
          rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · have hlt' := (List.pairwise_cons.mp hsc.1).1 q2 hrest; omega

private lemma checkQ1List_sound {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6)
    (hq2_hi : q2 ≤ 788) (hδ_mem : sigma 1 n - 2 * n ∈ getMiss2From q1 q2 (getMiss1 q1)) :
    ∀ lo ps, SuffixComplete lo ps → lo ≤ q1 → checkQ1List ps = true → False := by
  intro lo ps
  induction ps generalizing lo with
  | nil =>
    intro hsc hlo _
    have hmem := hsc.2.2 q1 C.hq1 hlo (by have := C.h613; omega)
    exact List.not_mem_nil hmem
  | cons p rest ih =>
    intro hsc hlo hchk
    simp only [checkQ1List] at hchk
    by_cases hp_gt : p > 613
    · have hmem := hsc.2.2 q1 C.hq1 hlo (by have := C.h613; omega)
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have := C.h613; omega
      · have hlt := (List.pairwise_cons.mp hsc.1).1 q1 hrest; have := C.h613; omega
    · rw [if_neg hp_gt] at hchk
      simp only [Bool.and_eq_true] at hchk
      by_cases hpeq : p = q1
      · subst hpeq
        exact checkQ2List_sound C hq2_hi hδ_mem (p + 1) rest (suffixComplete_tail hsc hlo)
          (by have := C.h12; omega) hchk.1
      · by_cases hlt : p < q1
        · by_cases hlo_p : lo ≤ p
          · exact ih (p + 1) (suffixComplete_tail hsc hlo_p) (by omega) hchk.2
          · exact ih lo (suffixComplete_cons_gt hsc (by omega)) hlo hchk.2
        · have hmem := hsc.2.2 q1 C.hq1 hlo (by have := C.h613; omega)
          rcases List.mem_cons.mp hmem with rfl | hrest
          · omega
          · have hlt' := (List.pairwise_cons.mp hsc.1).1 q1 hrest; omega

/- #### Chunked Kernel Evaluation of `checkQ1List primesList = true` -/


private def nthOpt : List ℕ → ℕ → Option ℕ
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: rest, k + 1 => nthOpt rest k

private lemma drop_eq_cons_of_nthOpt {l : List ℕ} {i x : ℕ} (h : nthOpt l i = some x) :
    l.drop i = x :: l.drop (i + 1) := by
  induction l generalizing i with
  | nil => cases h
  | cons a rest ih =>
    cases i with
    | zero => cases h; rfl
    | succ k => exact ih h

private lemma checkQ2Pair_of_split {q1 q2 : ℕ} {miss1 rest2 : List ℕ}
    (h1 : checkQ3 q1 q2 (q1 * q2) ((q1 + 1) * (q2 + 1))
      (filterMod357 ((q1 + 1) * (q2 + 1)) (getMiss2From q1 q2 miss1)) rest2 = true)
    (h2 : checkQ2Pows q1 q2 q1 (q1 + 1) rest2 (getMiss2From q1 q2 miss1) 7 (q2 * q2) ((q2 + 1) * q2 + 1) = true)
    (h3 : checkQ1PowsForQ2 q1 q2 rest2 (getMiss2From q1 q2 miss1) 7 (q1 * q1) ((q1 + 1) * q1 + 1) = true) :
    checkQ2Pair q1 q2 miss1 rest2 = true := by
  unfold checkQ2Pair
  dsimp only
  by_cases he : (getMiss2From q1 q2 miss1).isEmpty = true
  · rw [if_pos he]
  · rw [if_neg he]
    unfold checkQ1PowsForQ2
    dsimp only
    by_cases hc1 : q1 * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) * (q1 + 2) > M_CAP_M
    · rw [if_pos hc1]
    · rw [if_neg hc1, Bool.and_eq_true]
      refine ⟨?_, h3⟩
      by_cases hc2 : (q1 * q2 * q2 * q2 * q2 * q2 ≤ M_CAP_M &&
          104 * (q1 + 1) * q2 * q2 * q2 * q2 * q2 > 105 * q1 * (q2 - 1) * (q2 - 1) * (q2 - 1) * (q2 - 1) * (q2 - 1)) = true
      · rw [if_pos hc2]
        unfold checkQ2Pows
        dsimp only
        by_cases hq2c : q1 * q2 * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) > M_CAP_M
        · rw [if_pos hq2c]
        · rw [if_neg hq2c, Bool.and_eq_true]
          refine ⟨?_, h2⟩
          by_cases hdef : 104 * ((q1 + 1) * (q2 + 1)) < 105 * (q1 * q2)
          · rw [if_pos hdef]
            by_cases hab : 104 * ((q1 + 1) * (q2 + 1)) * (q2 + 2) * (q2 + 2) * (q2 + 2) * (q2 + 2) >
                105 * (q1 * q2) * (q2 + 1) * (q2 + 1) * (q2 + 1) * (q2 + 1)
            · rw [if_pos hab]
              by_cases he2 : (filterMod357 ((q1 + 1) * (q2 + 1)) (getMiss2From q1 q2 miss1)).isEmpty = true
              · rw [if_pos he2]
              · rw [if_neg he2]; exact h1
            · rw [if_neg hab]
          · rw [if_neg hdef]
      · rw [if_neg hc2]

private lemma q1_311_ok : checkQ2List 311 (getMiss1 311) (primesList.drop 1) = true := by decide
private def miss1_313 : List ℕ := [630, 2190, 5946, 9702]
private lemma miss1_313_eq : getMiss1 313 = miss1_313 := by decide
private lemma pair_313_631_c1 : checkQ3Take 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 2 (primesList.drop 52) = true := by decide
private lemma pair_313_631_c2 : checkQ3Take 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 3 (primesList.drop 54) = true := by decide
private lemma pair_313_631_c3 : checkQ3Take 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 4 (primesList.drop 57) = true := by decide
private lemma pair_313_631_c4 : checkQ3Take 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 13 (primesList.drop 61) = true := by decide
private lemma pair_313_631_c5 : checkQ3 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) (primesList.drop 74) = true := by decide
private lemma pair_313_631_hi2 : checkQ2Pows 313 631 313 314 (primesList.drop 52) (getMiss2From 313 631 miss1_313) 7 (631 * 631) ((631 + 1) * 631 + 1) = true := by decide
private lemma pair_313_631_hi1 : checkQ1PowsForQ2 313 631 (primesList.drop 52) (getMiss2From 313 631 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_631_ok : checkQ2Pair 313 631 miss1_313 (primesList.drop 52) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_631_hi2 pair_313_631_hi1
  have h_4 : checkQ3 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) (primesList.drop 61) = true :=
    checkQ3_of_take_drop 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 13 (primesList.drop 61) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_631_c4 (by simpa [List.drop_drop] using pair_313_631_c5)
  have h_3 : checkQ3 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) (primesList.drop 57) = true :=
    checkQ3_of_take_drop 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 4 (primesList.drop 57) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_631_c3 (by simpa [List.drop_drop] using h_4)
  have h_2 : checkQ3 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) (primesList.drop 54) = true :=
    checkQ3_of_take_drop 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 3 (primesList.drop 54) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_631_c2 (by simpa [List.drop_drop] using h_3)
  have h_1 : checkQ3 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) (primesList.drop 52) = true :=
    checkQ3_of_take_drop 313 631 (313 * 631) (314 * 632) (filterMod357 (314 * 632) (getMiss2From 313 631 miss1_313)) 2 (primesList.drop 52) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_631_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_313_641_c1 : checkQ3Take 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) 3 (primesList.drop 53) = true := by decide
private lemma pair_313_641_c2 : checkQ3Take 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) 4 (primesList.drop 56) = true := by decide
private lemma pair_313_641_c3 : checkQ3Take 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) 10 (primesList.drop 60) = true := by decide
private lemma pair_313_641_c4 : checkQ3 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) (primesList.drop 70) = true := by decide
private lemma pair_313_641_hi2 : checkQ2Pows 313 641 313 314 (primesList.drop 53) (getMiss2From 313 641 miss1_313) 7 (641 * 641) ((641 + 1) * 641 + 1) = true := by decide
private lemma pair_313_641_hi1 : checkQ1PowsForQ2 313 641 (primesList.drop 53) (getMiss2From 313 641 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_641_ok : checkQ2Pair 313 641 miss1_313 (primesList.drop 53) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_641_hi2 pair_313_641_hi1
  have h_3 : checkQ3 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) (primesList.drop 60) = true :=
    checkQ3_of_take_drop 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) 10 (primesList.drop 60) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_641_c3 (by simpa [List.drop_drop] using pair_313_641_c4)
  have h_2 : checkQ3 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) (primesList.drop 56) = true :=
    checkQ3_of_take_drop 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) 4 (primesList.drop 56) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_641_c2 (by simpa [List.drop_drop] using h_3)
  have h_1 : checkQ3 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) (primesList.drop 53) = true :=
    checkQ3_of_take_drop 313 641 (313 * 641) (314 * 642) (filterMod357 (314 * 642) (getMiss2From 313 641 miss1_313)) 3 (primesList.drop 53) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_641_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_313_643_c1 : checkQ3Take 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) 3 (primesList.drop 54) = true := by decide
private lemma pair_313_643_c2 : checkQ3Take 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) 5 (primesList.drop 57) = true := by decide
private lemma pair_313_643_c3 : checkQ3 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) (primesList.drop 62) = true := by decide
private lemma pair_313_643_hi2 : checkQ2Pows 313 643 313 314 (primesList.drop 54) (getMiss2From 313 643 miss1_313) 7 (643 * 643) ((643 + 1) * 643 + 1) = true := by decide
private lemma pair_313_643_hi1 : checkQ1PowsForQ2 313 643 (primesList.drop 54) (getMiss2From 313 643 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_643_ok : checkQ2Pair 313 643 miss1_313 (primesList.drop 54) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_643_hi2 pair_313_643_hi1
  have h_2 : checkQ3 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) (primesList.drop 57) = true :=
    checkQ3_of_take_drop 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) 5 (primesList.drop 57) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_643_c2 (by simpa [List.drop_drop] using pair_313_643_c3)
  have h_1 : checkQ3 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) (primesList.drop 54) = true :=
    checkQ3_of_take_drop 313 643 (313 * 643) (314 * 644) (filterMod357 (314 * 644) (getMiss2From 313 643 miss1_313)) 3 (primesList.drop 54) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_643_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_313_647_c1 : checkQ3Take 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) 4 (primesList.drop 55) = true := by decide
private lemma pair_313_647_c2 : checkQ3Take 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) 8 (primesList.drop 59) = true := by decide
private lemma pair_313_647_c3 : checkQ3 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) (primesList.drop 67) = true := by decide
private lemma pair_313_647_hi2 : checkQ2Pows 313 647 313 314 (primesList.drop 55) (getMiss2From 313 647 miss1_313) 7 (647 * 647) ((647 + 1) * 647 + 1) = true := by decide
private lemma pair_313_647_hi1 : checkQ1PowsForQ2 313 647 (primesList.drop 55) (getMiss2From 313 647 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_647_ok : checkQ2Pair 313 647 miss1_313 (primesList.drop 55) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_647_hi2 pair_313_647_hi1
  have h_2 : checkQ3 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) (primesList.drop 59) = true :=
    checkQ3_of_take_drop 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) 8 (primesList.drop 59) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_647_c2 (by simpa [List.drop_drop] using pair_313_647_c3)
  have h_1 : checkQ3 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) (primesList.drop 55) = true :=
    checkQ3_of_take_drop 313 647 (313 * 647) (314 * 648) (filterMod357 (314 * 648) (getMiss2From 313 647 miss1_313)) 4 (primesList.drop 55) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_647_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_313_653_c1 : checkQ3Take 313 653 (313 * 653) (314 * 654) (filterMod357 (314 * 654) (getMiss2From 313 653 miss1_313)) 5 (primesList.drop 56) = true := by decide
private lemma pair_313_653_c2 : checkQ3 313 653 (313 * 653) (314 * 654) (filterMod357 (314 * 654) (getMiss2From 313 653 miss1_313)) (primesList.drop 61) = true := by decide
private lemma pair_313_653_hi2 : checkQ2Pows 313 653 313 314 (primesList.drop 56) (getMiss2From 313 653 miss1_313) 7 (653 * 653) ((653 + 1) * 653 + 1) = true := by decide
private lemma pair_313_653_hi1 : checkQ1PowsForQ2 313 653 (primesList.drop 56) (getMiss2From 313 653 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_653_ok : checkQ2Pair 313 653 miss1_313 (primesList.drop 56) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_653_hi2 pair_313_653_hi1
  have h_1 : checkQ3 313 653 (313 * 653) (314 * 654) (filterMod357 (314 * 654) (getMiss2From 313 653 miss1_313)) (primesList.drop 56) = true :=
    checkQ3_of_take_drop 313 653 (313 * 653) (314 * 654) (filterMod357 (314 * 654) (getMiss2From 313 653 miss1_313)) 5 (primesList.drop 56) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_653_c1 (by simpa [List.drop_drop] using pair_313_653_c2)
  exact h_1
private lemma pair_313_659_c1 : checkQ3Take 313 659 (313 * 659) (314 * 660) (filterMod357 (314 * 660) (getMiss2From 313 659 miss1_313)) 6 (primesList.drop 57) = true := by decide
private lemma pair_313_659_c2 : checkQ3 313 659 (313 * 659) (314 * 660) (filterMod357 (314 * 660) (getMiss2From 313 659 miss1_313)) (primesList.drop 63) = true := by decide
private lemma pair_313_659_hi2 : checkQ2Pows 313 659 313 314 (primesList.drop 57) (getMiss2From 313 659 miss1_313) 7 (659 * 659) ((659 + 1) * 659 + 1) = true := by decide
private lemma pair_313_659_hi1 : checkQ1PowsForQ2 313 659 (primesList.drop 57) (getMiss2From 313 659 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_659_ok : checkQ2Pair 313 659 miss1_313 (primesList.drop 57) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_659_hi2 pair_313_659_hi1
  have h_1 : checkQ3 313 659 (313 * 659) (314 * 660) (filterMod357 (314 * 660) (getMiss2From 313 659 miss1_313)) (primesList.drop 57) = true :=
    checkQ3_of_take_drop 313 659 (313 * 659) (314 * 660) (filterMod357 (314 * 660) (getMiss2From 313 659 miss1_313)) 6 (primesList.drop 57) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_659_c1 (by simpa [List.drop_drop] using pair_313_659_c2)
  exact h_1
private lemma pair_313_661_c1 : checkQ3Take 313 661 (313 * 661) (314 * 662) (filterMod357 (314 * 662) (getMiss2From 313 661 miss1_313)) 8 (primesList.drop 58) = true := by decide
private lemma pair_313_661_c2 : checkQ3 313 661 (313 * 661) (314 * 662) (filterMod357 (314 * 662) (getMiss2From 313 661 miss1_313)) (primesList.drop 66) = true := by decide
private lemma pair_313_661_hi2 : checkQ2Pows 313 661 313 314 (primesList.drop 58) (getMiss2From 313 661 miss1_313) 7 (661 * 661) ((661 + 1) * 661 + 1) = true := by decide
private lemma pair_313_661_hi1 : checkQ1PowsForQ2 313 661 (primesList.drop 58) (getMiss2From 313 661 miss1_313) 7 (313 * 313) ((313 + 1) * 313 + 1) = true := by decide
private lemma pair_313_661_ok : checkQ2Pair 313 661 miss1_313 (primesList.drop 58) = true := by
  refine checkQ2Pair_of_split ?_ pair_313_661_hi2 pair_313_661_hi1
  have h_1 : checkQ3 313 661 (313 * 661) (314 * 662) (filterMod357 (314 * 662) (getMiss2From 313 661 miss1_313)) (primesList.drop 58) = true :=
    checkQ3_of_take_drop 313 661 (313 * 661) (314 * 662) (filterMod357 (314 * 662) (getMiss2From 313 661 miss1_313)) 8 (primesList.drop 58) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_313_661_c1 (by simpa [List.drop_drop] using pair_313_661_c2)
  exact h_1
private lemma q1_313_q2seg_1 : checkQ2Take 313 miss1_313 49 (primesList.drop 2) = true := by decide
private lemma q1_313_q2seg_9 : checkQ2Take 313 miss1_313 1 (primesList.drop 58) = true := by decide
private lemma q1_313_q2seg_10 : checkQ2Take 313 miss1_313 1 (primesList.drop 59) = true := by decide
private lemma q1_313_q2seg_11 : checkQ2Take 313 miss1_313 1 (primesList.drop 60) = true := by decide
private lemma q1_313_q2seg_12 : checkQ2Take 313 miss1_313 2 (primesList.drop 61) = true := by decide
private lemma q1_313_q2tail : checkQ2List 313 miss1_313 (primesList.drop 63) = true := by decide
private lemma q1_313_ok : checkQ2List 313 (getMiss1 313) (primesList.drop 2) = true := by
  rw [miss1_313_eq]
  have hq2_11 : checkQ2List 313 miss1_313 (primesList.drop 61) = true :=
    checkQ2List_of_take_drop 313 miss1_313 2 (primesList.drop 61) q1_313_q2seg_12 (by simpa [List.drop_drop] using q1_313_q2tail)
  have hq2_10 : checkQ2List 313 miss1_313 (primesList.drop 60) = true :=
    checkQ2List_of_take_drop 313 miss1_313 1 (primesList.drop 60) q1_313_q2seg_11 (by simpa [List.drop_drop] using hq2_11)
  have hq2_9 : checkQ2List 313 miss1_313 (primesList.drop 59) = true :=
    checkQ2List_of_take_drop 313 miss1_313 1 (primesList.drop 59) q1_313_q2seg_10 (by simpa [List.drop_drop] using hq2_10)
  have hq2_8 : checkQ2List 313 miss1_313 (primesList.drop 58) = true :=
    checkQ2List_of_take_drop 313 miss1_313 1 (primesList.drop 58) q1_313_q2seg_9 (by simpa [List.drop_drop] using hq2_9)
  have hcons_7 : primesList.drop 57 = 661 :: primesList.drop 58 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_7 : checkQ2List 313 miss1_313 (primesList.drop 57) = true := by
    rw [hcons_7]; simp only [checkQ2List, show ¬ (661 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_661_ok, hq2_8⟩
  have hcons_6 : primesList.drop 56 = 659 :: primesList.drop 57 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_6 : checkQ2List 313 miss1_313 (primesList.drop 56) = true := by
    rw [hcons_6]; simp only [checkQ2List, show ¬ (659 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_659_ok, hq2_7⟩
  have hcons_5 : primesList.drop 55 = 653 :: primesList.drop 56 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_5 : checkQ2List 313 miss1_313 (primesList.drop 55) = true := by
    rw [hcons_5]; simp only [checkQ2List, show ¬ (653 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_653_ok, hq2_6⟩
  have hcons_4 : primesList.drop 54 = 647 :: primesList.drop 55 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_4 : checkQ2List 313 miss1_313 (primesList.drop 54) = true := by
    rw [hcons_4]; simp only [checkQ2List, show ¬ (647 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_647_ok, hq2_5⟩
  have hcons_3 : primesList.drop 53 = 643 :: primesList.drop 54 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_3 : checkQ2List 313 miss1_313 (primesList.drop 53) = true := by
    rw [hcons_3]; simp only [checkQ2List, show ¬ (643 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_643_ok, hq2_4⟩
  have hcons_2 : primesList.drop 52 = 641 :: primesList.drop 53 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_2 : checkQ2List 313 miss1_313 (primesList.drop 52) = true := by
    rw [hcons_2]; simp only [checkQ2List, show ¬ (641 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_641_ok, hq2_3⟩
  have hcons_1 : primesList.drop 51 = 631 :: primesList.drop 52 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_1 : checkQ2List 313 miss1_313 (primesList.drop 51) = true := by
    rw [hcons_1]; simp only [checkQ2List, show ¬ (631 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_313_631_ok, hq2_2⟩
  have hq2_0 : checkQ2List 313 miss1_313 (primesList.drop 2) = true :=
    checkQ2List_of_take_drop 313 miss1_313 49 (primesList.drop 2) q1_313_q2seg_1 (by simpa [List.drop_drop] using hq2_1)
  exact hq2_0
private def miss1_317 : List ℕ := [630, 942, 1578, 2214, 2850, 3798, 4434, 5382, 6018, 6654, 7602, 8238, 9186, 9822, 10458, 11406]
private lemma miss1_317_eq : getMiss1 317 = miss1_317 := by decide
private lemma pair_317_631_c1 : checkQ3Take 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) 3 (primesList.drop 52) = true := by decide
private lemma pair_317_631_c2 : checkQ3Take 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) 4 (primesList.drop 55) = true := by decide
private lemma pair_317_631_c3 : checkQ3Take 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) 8 (primesList.drop 59) = true := by decide
private lemma pair_317_631_c4 : checkQ3 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) (primesList.drop 67) = true := by decide
private lemma pair_317_631_hi2 : checkQ2Pows 317 631 317 318 (primesList.drop 52) (getMiss2From 317 631 miss1_317) 7 (631 * 631) ((631 + 1) * 631 + 1) = true := by decide
private lemma pair_317_631_hi1 : checkQ1PowsForQ2 317 631 (primesList.drop 52) (getMiss2From 317 631 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_631_ok : checkQ2Pair 317 631 miss1_317 (primesList.drop 52) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_631_hi2 pair_317_631_hi1
  have h_3 : checkQ3 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) (primesList.drop 59) = true :=
    checkQ3_of_take_drop 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) 8 (primesList.drop 59) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_631_c3 (by simpa [List.drop_drop] using pair_317_631_c4)
  have h_2 : checkQ3 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) (primesList.drop 55) = true :=
    checkQ3_of_take_drop 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) 4 (primesList.drop 55) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_631_c2 (by simpa [List.drop_drop] using h_3)
  have h_1 : checkQ3 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) (primesList.drop 52) = true :=
    checkQ3_of_take_drop 317 631 (317 * 631) (318 * 632) (filterMod357 (318 * 632) (getMiss2From 317 631 miss1_317)) 3 (primesList.drop 52) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_631_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_317_641_c1 : checkQ3Take 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) 3 (primesList.drop 53) = true := by decide
private lemma pair_317_641_c2 : checkQ3Take 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) 5 (primesList.drop 56) = true := by decide
private lemma pair_317_641_c3 : checkQ3 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) (primesList.drop 61) = true := by decide
private lemma pair_317_641_hi2 : checkQ2Pows 317 641 317 318 (primesList.drop 53) (getMiss2From 317 641 miss1_317) 7 (641 * 641) ((641 + 1) * 641 + 1) = true := by decide
private lemma pair_317_641_hi1 : checkQ1PowsForQ2 317 641 (primesList.drop 53) (getMiss2From 317 641 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_641_ok : checkQ2Pair 317 641 miss1_317 (primesList.drop 53) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_641_hi2 pair_317_641_hi1
  have h_2 : checkQ3 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) (primesList.drop 56) = true :=
    checkQ3_of_take_drop 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) 5 (primesList.drop 56) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_641_c2 (by simpa [List.drop_drop] using pair_317_641_c3)
  have h_1 : checkQ3 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) (primesList.drop 53) = true :=
    checkQ3_of_take_drop 317 641 (317 * 641) (318 * 642) (filterMod357 (318 * 642) (getMiss2From 317 641 miss1_317)) 3 (primesList.drop 53) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_641_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_317_643_c1 : checkQ3Take 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) 4 (primesList.drop 54) = true := by decide
private lemma pair_317_643_c2 : checkQ3Take 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) 8 (primesList.drop 58) = true := by decide
private lemma pair_317_643_c3 : checkQ3 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) (primesList.drop 66) = true := by decide
private lemma pair_317_643_hi2 : checkQ2Pows 317 643 317 318 (primesList.drop 54) (getMiss2From 317 643 miss1_317) 7 (643 * 643) ((643 + 1) * 643 + 1) = true := by decide
private lemma pair_317_643_hi1 : checkQ1PowsForQ2 317 643 (primesList.drop 54) (getMiss2From 317 643 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_643_ok : checkQ2Pair 317 643 miss1_317 (primesList.drop 54) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_643_hi2 pair_317_643_hi1
  have h_2 : checkQ3 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) (primesList.drop 58) = true :=
    checkQ3_of_take_drop 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) 8 (primesList.drop 58) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_643_c2 (by simpa [List.drop_drop] using pair_317_643_c3)
  have h_1 : checkQ3 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) (primesList.drop 54) = true :=
    checkQ3_of_take_drop 317 643 (317 * 643) (318 * 644) (filterMod357 (318 * 644) (getMiss2From 317 643 miss1_317)) 4 (primesList.drop 54) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_643_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_317_647_c1 : checkQ3Take 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) 4 (primesList.drop 55) = true := by decide
private lemma pair_317_647_c2 : checkQ3Take 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) 12 (primesList.drop 59) = true := by decide
private lemma pair_317_647_c3 : checkQ3 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) (primesList.drop 71) = true := by decide
private lemma pair_317_647_hi2 : checkQ2Pows 317 647 317 318 (primesList.drop 55) (getMiss2From 317 647 miss1_317) 7 (647 * 647) ((647 + 1) * 647 + 1) = true := by decide
private lemma pair_317_647_hi1 : checkQ1PowsForQ2 317 647 (primesList.drop 55) (getMiss2From 317 647 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_647_ok : checkQ2Pair 317 647 miss1_317 (primesList.drop 55) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_647_hi2 pair_317_647_hi1
  have h_2 : checkQ3 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) (primesList.drop 59) = true :=
    checkQ3_of_take_drop 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) 12 (primesList.drop 59) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_647_c2 (by simpa [List.drop_drop] using pair_317_647_c3)
  have h_1 : checkQ3 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) (primesList.drop 55) = true :=
    checkQ3_of_take_drop 317 647 (317 * 647) (318 * 648) (filterMod357 (318 * 648) (getMiss2From 317 647 miss1_317)) 4 (primesList.drop 55) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_647_c1 (by simpa [List.drop_drop] using h_2)
  exact h_1
private lemma pair_317_653_c1 : checkQ3Take 317 653 (317 * 653) (318 * 654) (filterMod357 (318 * 654) (getMiss2From 317 653 miss1_317)) 5 (primesList.drop 56) = true := by decide
private lemma pair_317_653_c2 : checkQ3 317 653 (317 * 653) (318 * 654) (filterMod357 (318 * 654) (getMiss2From 317 653 miss1_317)) (primesList.drop 61) = true := by decide
private lemma pair_317_653_hi2 : checkQ2Pows 317 653 317 318 (primesList.drop 56) (getMiss2From 317 653 miss1_317) 7 (653 * 653) ((653 + 1) * 653 + 1) = true := by decide
private lemma pair_317_653_hi1 : checkQ1PowsForQ2 317 653 (primesList.drop 56) (getMiss2From 317 653 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_653_ok : checkQ2Pair 317 653 miss1_317 (primesList.drop 56) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_653_hi2 pair_317_653_hi1
  have h_1 : checkQ3 317 653 (317 * 653) (318 * 654) (filterMod357 (318 * 654) (getMiss2From 317 653 miss1_317)) (primesList.drop 56) = true :=
    checkQ3_of_take_drop 317 653 (317 * 653) (318 * 654) (filterMod357 (318 * 654) (getMiss2From 317 653 miss1_317)) 5 (primesList.drop 56) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_653_c1 (by simpa [List.drop_drop] using pair_317_653_c2)
  exact h_1
private lemma pair_317_659_c1 : checkQ3Take 317 659 (317 * 659) (318 * 660) (filterMod357 (318 * 660) (getMiss2From 317 659 miss1_317)) 7 (primesList.drop 57) = true := by decide
private lemma pair_317_659_c2 : checkQ3 317 659 (317 * 659) (318 * 660) (filterMod357 (318 * 660) (getMiss2From 317 659 miss1_317)) (primesList.drop 64) = true := by decide
private lemma pair_317_659_hi2 : checkQ2Pows 317 659 317 318 (primesList.drop 57) (getMiss2From 317 659 miss1_317) 7 (659 * 659) ((659 + 1) * 659 + 1) = true := by decide
private lemma pair_317_659_hi1 : checkQ1PowsForQ2 317 659 (primesList.drop 57) (getMiss2From 317 659 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_659_ok : checkQ2Pair 317 659 miss1_317 (primesList.drop 57) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_659_hi2 pair_317_659_hi1
  have h_1 : checkQ3 317 659 (317 * 659) (318 * 660) (filterMod357 (318 * 660) (getMiss2From 317 659 miss1_317)) (primesList.drop 57) = true :=
    checkQ3_of_take_drop 317 659 (317 * 659) (318 * 660) (filterMod357 (318 * 660) (getMiss2From 317 659 miss1_317)) 7 (primesList.drop 57) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_659_c1 (by simpa [List.drop_drop] using pair_317_659_c2)
  exact h_1
private lemma pair_317_661_c1 : checkQ3Take 317 661 (317 * 661) (318 * 662) (filterMod357 (318 * 662) (getMiss2From 317 661 miss1_317)) 10 (primesList.drop 58) = true := by decide
private lemma pair_317_661_c2 : checkQ3 317 661 (317 * 661) (318 * 662) (filterMod357 (318 * 662) (getMiss2From 317 661 miss1_317)) (primesList.drop 68) = true := by decide
private lemma pair_317_661_hi2 : checkQ2Pows 317 661 317 318 (primesList.drop 58) (getMiss2From 317 661 miss1_317) 7 (661 * 661) ((661 + 1) * 661 + 1) = true := by decide
private lemma pair_317_661_hi1 : checkQ1PowsForQ2 317 661 (primesList.drop 58) (getMiss2From 317 661 miss1_317) 7 (317 * 317) ((317 + 1) * 317 + 1) = true := by decide
private lemma pair_317_661_ok : checkQ2Pair 317 661 miss1_317 (primesList.drop 58) = true := by
  refine checkQ2Pair_of_split ?_ pair_317_661_hi2 pair_317_661_hi1
  have h_1 : checkQ3 317 661 (317 * 661) (318 * 662) (filterMod357 (318 * 662) (getMiss2From 317 661 miss1_317)) (primesList.drop 58) = true :=
    checkQ3_of_take_drop 317 661 (317 * 661) (318 * 662) (filterMod357 (318 * 662) (getMiss2From 317 661 miss1_317)) 10 (primesList.drop 58) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_317_661_c1 (by simpa [List.drop_drop] using pair_317_661_c2)
  exact h_1
private lemma q1_317_q2seg_1 : checkQ2Take 317 miss1_317 48 (primesList.drop 3) = true := by decide
private lemma q1_317_q2seg_9 : checkQ2Take 317 miss1_317 1 (primesList.drop 58) = true := by decide
private lemma q1_317_q2seg_10 : checkQ2Take 317 miss1_317 1 (primesList.drop 59) = true := by decide
private lemma q1_317_q2seg_11 : checkQ2Take 317 miss1_317 2 (primesList.drop 60) = true := by decide
private lemma q1_317_q2tail : checkQ2List 317 miss1_317 (primesList.drop 62) = true := by decide
private lemma q1_317_ok : checkQ2List 317 (getMiss1 317) (primesList.drop 3) = true := by
  rw [miss1_317_eq]
  have hq2_10 : checkQ2List 317 miss1_317 (primesList.drop 60) = true :=
    checkQ2List_of_take_drop 317 miss1_317 2 (primesList.drop 60) q1_317_q2seg_11 (by simpa [List.drop_drop] using q1_317_q2tail)
  have hq2_9 : checkQ2List 317 miss1_317 (primesList.drop 59) = true :=
    checkQ2List_of_take_drop 317 miss1_317 1 (primesList.drop 59) q1_317_q2seg_10 (by simpa [List.drop_drop] using hq2_10)
  have hq2_8 : checkQ2List 317 miss1_317 (primesList.drop 58) = true :=
    checkQ2List_of_take_drop 317 miss1_317 1 (primesList.drop 58) q1_317_q2seg_9 (by simpa [List.drop_drop] using hq2_9)
  have hcons_7 : primesList.drop 57 = 661 :: primesList.drop 58 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_7 : checkQ2List 317 miss1_317 (primesList.drop 57) = true := by
    rw [hcons_7]; simp only [checkQ2List, show ¬ (661 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_661_ok, hq2_8⟩
  have hcons_6 : primesList.drop 56 = 659 :: primesList.drop 57 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_6 : checkQ2List 317 miss1_317 (primesList.drop 56) = true := by
    rw [hcons_6]; simp only [checkQ2List, show ¬ (659 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_659_ok, hq2_7⟩
  have hcons_5 : primesList.drop 55 = 653 :: primesList.drop 56 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_5 : checkQ2List 317 miss1_317 (primesList.drop 55) = true := by
    rw [hcons_5]; simp only [checkQ2List, show ¬ (653 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_653_ok, hq2_6⟩
  have hcons_4 : primesList.drop 54 = 647 :: primesList.drop 55 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_4 : checkQ2List 317 miss1_317 (primesList.drop 54) = true := by
    rw [hcons_4]; simp only [checkQ2List, show ¬ (647 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_647_ok, hq2_5⟩
  have hcons_3 : primesList.drop 53 = 643 :: primesList.drop 54 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_3 : checkQ2List 317 miss1_317 (primesList.drop 53) = true := by
    rw [hcons_3]; simp only [checkQ2List, show ¬ (643 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_643_ok, hq2_4⟩
  have hcons_2 : primesList.drop 52 = 641 :: primesList.drop 53 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_2 : checkQ2List 317 miss1_317 (primesList.drop 52) = true := by
    rw [hcons_2]; simp only [checkQ2List, show ¬ (641 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_641_ok, hq2_3⟩
  have hcons_1 : primesList.drop 51 = 631 :: primesList.drop 52 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_1 : checkQ2List 317 miss1_317 (primesList.drop 51) = true := by
    rw [hcons_1]; simp only [checkQ2List, show ¬ (631 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_317_631_ok, hq2_2⟩
  have hq2_0 : checkQ2List 317 miss1_317 (primesList.drop 3) = true :=
    checkQ2List_of_take_drop 317 miss1_317 48 (primesList.drop 3) q1_317_q2seg_1 (by simpa [List.drop_drop] using hq2_1)
  exact hq2_0
private def miss1_331 : List ℕ := [642, 966, 978, 990, 1638, 1962, 2298, 2634, 2958, 3954, 4614, 5610, 5934, 6270, 6606, 6930, 7926, 8586, 9582, 9906, 10242, 10578, 10902]
private lemma miss1_331_eq : getMiss1 331 = miss1_331 := by decide
private lemma pair_331_347_c1 : checkQ3Take 331 347 (331 * 347) (332 * 348) (filterMod357 (332 * 348) (getMiss2From 331 347 miss1_331)) 54 (primesList.drop 6) = true := by decide
private lemma pair_331_347_c2 : checkQ3 331 347 (331 * 347) (332 * 348) (filterMod357 (332 * 348) (getMiss2From 331 347 miss1_331)) (primesList.drop 60) = true := by decide
private lemma pair_331_347_hi2 : checkQ2Pows 331 347 331 332 (primesList.drop 6) (getMiss2From 331 347 miss1_331) 7 (347 * 347) ((347 + 1) * 347 + 1) = true := by decide
private lemma pair_331_347_hi1 : checkQ1PowsForQ2 331 347 (primesList.drop 6) (getMiss2From 331 347 miss1_331) 7 (331 * 331) ((331 + 1) * 331 + 1) = true := by decide
private lemma pair_331_347_ok : checkQ2Pair 331 347 miss1_331 (primesList.drop 6) = true := by
  refine checkQ2Pair_of_split ?_ pair_331_347_hi2 pair_331_347_hi1
  have h_1 : checkQ3 331 347 (331 * 347) (332 * 348) (filterMod357 (332 * 348) (getMiss2From 331 347 miss1_331)) (primesList.drop 6) = true :=
    checkQ3_of_take_drop 331 347 (331 * 347) (332 * 348) (filterMod357 (332 * 348) (getMiss2From 331 347 miss1_331)) 54 (primesList.drop 6) (by rw [List.length_drop]; have := primesList_len_le; omega) pair_331_347_c1 (by simpa [List.drop_drop] using pair_331_347_c2)
  exact h_1
private lemma q1_331_q2seg_1 : checkQ2Take 331 miss1_331 1 (primesList.drop 4) = true := by decide
private lemma q1_331_q2tail : checkQ2List 331 miss1_331 (primesList.drop 6) = true := by decide
private lemma q1_331_ok : checkQ2List 331 (getMiss1 331) (primesList.drop 4) = true := by
  rw [miss1_331_eq]
  have hcons_1 : primesList.drop 5 = 347 :: primesList.drop 6 := drop_eq_cons_of_nthOpt (by decide)
  have hq2_1 : checkQ2List 331 miss1_331 (primesList.drop 5) = true := by
    rw [hcons_1]; simp only [checkQ2List, show ¬ (347 > 788) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨pair_331_347_ok, q1_331_q2tail⟩
  have hq2_0 : checkQ2List 331 miss1_331 (primesList.drop 4) = true :=
    checkQ2List_of_take_drop 331 miss1_331 1 (primesList.drop 4) q1_331_q2seg_1 (by simpa [List.drop_drop] using hq2_1)
  exact hq2_0
private lemma q1_tail_337_c1 : checkQ1Take 1 (primesList.drop 4) = true := by decide
private lemma q1_tail_337_c2 : checkQ1Take 3 (primesList.drop 5) = true := by decide
private lemma q1_tail_337_c3 : checkQ1Take 3 (primesList.drop 8) = true := by decide
private lemma q1_tail_337_c4 : checkQ1Take 3 (primesList.drop 11) = true := by decide
private lemma q1_tail_337_c5 : checkQ1Take 3 (primesList.drop 14) = true := by decide
private lemma q1_tail_337_c6 : checkQ1Take 3 (primesList.drop 17) = true := by decide
private lemma q1_tail_337_c7 : checkQ1Take 3 (primesList.drop 20) = true := by decide
private lemma q1_tail_337_c8 : checkQ1Take 3 (primesList.drop 23) = true := by decide
private lemma q1_tail_337_c9 : checkQ1Take 3 (primesList.drop 26) = true := by decide
private lemma q1_tail_337_c10 : checkQ1Take 3 (primesList.drop 29) = true := by decide
private lemma q1_tail_337_c11 : checkQ1Take 3 (primesList.drop 32) = true := by decide
private lemma q1_tail_337_c12 : checkQ1Take 3 (primesList.drop 35) = true := by decide
private lemma q1_tail_337_c13 : checkQ1Take 3 (primesList.drop 38) = true := by decide
private lemma q1_tail_337_c14 : checkQ1Take 3 (primesList.drop 41) = true := by decide
private lemma q1_tail_337_c15 : checkQ1Take 3 (primesList.drop 44) = true := by decide
private lemma q1_tail_337_c16 : checkQ1Take 2 (primesList.drop 47) = true := by decide
private lemma q1_tail_337_end : checkQ1List (primesList.drop 49) = true := by decide
private lemma q1_tail_337_ok : checkQ1List (primesList.drop 4) = true := by
  have ht_16 := checkQ1List_of_take_drop 2 (primesList.drop 47) q1_tail_337_c16 (by simpa [List.drop_drop] using q1_tail_337_end)
  have ht_15 := checkQ1List_of_take_drop 3 (primesList.drop 44) q1_tail_337_c15 (by simpa [List.drop_drop] using ht_16)
  have ht_14 := checkQ1List_of_take_drop 3 (primesList.drop 41) q1_tail_337_c14 (by simpa [List.drop_drop] using ht_15)
  have ht_13 := checkQ1List_of_take_drop 3 (primesList.drop 38) q1_tail_337_c13 (by simpa [List.drop_drop] using ht_14)
  have ht_12 := checkQ1List_of_take_drop 3 (primesList.drop 35) q1_tail_337_c12 (by simpa [List.drop_drop] using ht_13)
  have ht_11 := checkQ1List_of_take_drop 3 (primesList.drop 32) q1_tail_337_c11 (by simpa [List.drop_drop] using ht_12)
  have ht_10 := checkQ1List_of_take_drop 3 (primesList.drop 29) q1_tail_337_c10 (by simpa [List.drop_drop] using ht_11)
  have ht_9 := checkQ1List_of_take_drop 3 (primesList.drop 26) q1_tail_337_c9 (by simpa [List.drop_drop] using ht_10)
  have ht_8 := checkQ1List_of_take_drop 3 (primesList.drop 23) q1_tail_337_c8 (by simpa [List.drop_drop] using ht_9)
  have ht_7 := checkQ1List_of_take_drop 3 (primesList.drop 20) q1_tail_337_c7 (by simpa [List.drop_drop] using ht_8)
  have ht_6 := checkQ1List_of_take_drop 3 (primesList.drop 17) q1_tail_337_c6 (by simpa [List.drop_drop] using ht_7)
  have ht_5 := checkQ1List_of_take_drop 3 (primesList.drop 14) q1_tail_337_c5 (by simpa [List.drop_drop] using ht_6)
  have ht_4 := checkQ1List_of_take_drop 3 (primesList.drop 11) q1_tail_337_c4 (by simpa [List.drop_drop] using ht_5)
  have ht_3 := checkQ1List_of_take_drop 3 (primesList.drop 8) q1_tail_337_c3 (by simpa [List.drop_drop] using ht_4)
  have ht_2 := checkQ1List_of_take_drop 3 (primesList.drop 5) q1_tail_337_c2 (by simpa [List.drop_drop] using ht_3)
  exact checkQ1List_of_take_drop 1 (primesList.drop 4) q1_tail_337_c1 (by simpa [List.drop_drop] using ht_2)

private lemma checkAllQ1_true : checkQ1List primesList = true := by
  have hc0 : primesList = 311 :: primesList.drop 1 := drop_eq_cons_of_nthOpt (i := 0) (by decide)
  have hc1 : primesList.drop 1 = 313 :: primesList.drop 2 := drop_eq_cons_of_nthOpt (by decide)
  have hc2 : primesList.drop 2 = 317 :: primesList.drop 3 := drop_eq_cons_of_nthOpt (by decide)
  have hc3 : primesList.drop 3 = 331 :: primesList.drop 4 := drop_eq_cons_of_nthOpt (by decide)
  have h3 : checkQ1List (primesList.drop 3) = true := by
    rw [hc3]; simp only [checkQ1List, show ¬ (331 > 613) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨q1_331_ok, q1_tail_337_ok⟩
  have h2 : checkQ1List (primesList.drop 2) = true := by
    rw [hc2]; simp only [checkQ1List, show ¬ (317 > 613) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨q1_317_ok, h3⟩
  have h1 : checkQ1List (primesList.drop 1) = true := by
    rw [hc1]; simp only [checkQ1List, show ¬ (313 > 613) by omega, ↓reduceIte, Bool.and_eq_true]
    exact ⟨q1_313_ok, h2⟩
  rw [hc0]; simp only [checkQ1List, show ¬ (311 > 613) by omega, ↓reduceIte, Bool.and_eq_true]
  exact ⟨q1_311_ok, h1⟩

private lemma primesList_bounds : ∀ x ∈ primesList, 2 ≤ x ∧ x ≤ 2803 := by
  have hb1 : ∀ x ∈ primesQ1, 2 ≤ x ∧ x ≤ 2803 := by decide
  have hb2 : ∀ x ∈ primesQ2, 2 ≤ x ∧ x ≤ 2803 := by decide
  have hb3 : ∀ x ∈ primesQ3, 2 ≤ x ∧ x ≤ 2803 := by decide
  have hb4 : ∀ x ∈ primesQ4, 2 ≤ x ∧ x ≤ 2803 := by decide
  intro x hx
  simp only [primesList, List.mem_append] at hx
  rcases hx with ((h | h) | h) | h
  · exact hb1 x h
  · exact hb2 x h
  · exact hb3 x h
  · exact hb4 x h

private lemma close_311_613 {n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 : ℕ}
    (hn_lt : n < 10 ^ 21) (hab : n.Abundant)
    (hdef : ∀ d ∈ n.properDivisors, d.Deficient)
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (hq4 : q4.Prime) (hq5 : q5.Prime) (hq6 : q6.Prime)
    (h311 : 311 ≤ q1) (h613 : q1 ≤ 613)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4) (h45 : q4 < q5) (h56 : q5 < q6)
    (ha1 : 1 ≤ a1) (ha2 : 1 ≤ a2) (ha3 : 1 ≤ a3) (ha4 : 1 ≤ a4) (ha5 : 1 ≤ a5) (ha6 : 1 ≤ a6)
    (hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6)
    (hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6)
    (hmod12 : (sigma 1 n - 2 * n) % 12 = 6) : n.Pseudoperfect := by
  by_contra hnotpp
  have hnarrow := delta_narrow_311_613 hn_lt hab hnotpp hdef hq1 hq2 hq3 hq4 hq5 hq6
    h311 h613 h12 h23 h34 h45 h56 ha1 ha2 ha3 ha4 ha5 ha6 hn_eq hsig_eq hmod12
  have hcap : q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 ≤ M_CAP_M := by
    have hmul : 315 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) ≤ M_CAP := by
      have : 315 * (q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) = n := by
        rw [hn_eq]; ring
      unfold M_CAP; omega
    unfold M_CAP_M
    exact (Nat.le_div_iff_mul_le (by norm_num : 0 < 315)).mpr (by rw [mul_comm]; exact hmul)
  let C : CandCtx n q1 q2 q3 q4 q5 q6 a1 a2 a3 a4 a5 a6 :=
    ⟨hab, hnotpp, hdef, hq1, hq2, hq3, hq4, hq5, hq6, h311, h613, h12, h23, h34, h45, h56,
     ha1, ha2, ha3, ha4, ha5, ha6, hn_eq, hsig_eq, hcap, hmod12⟩
  -- hit2 q1 q2 (sigma 1 n - 2 * n) must be false!
  have hnhit2 : hit2 q1 q2 (sigma 1 n - 2 * n) = false := by
    by_contra h
    simp only [Bool.not_eq_false] at h
    rcases hit2_sound hq1 hq2 h311 h12 h with ⟨T, hT, hTsum⟩
    have hS0_sub : S0Finset q1 q2 ⊆ n.properDivisors := by
      have h315_12_dvd : 315 * q1 * q2 ∣ n := by
        rw [hn_eq]
        have h1 : 315 * q1 * q2 ∣ 315 * q1 ^ a1 * q2 ^ a2 := by
          have := mul_dvd_mul (mul_dvd_mul_left 315 (dvd_pow_self q1 (n := a1) (by omega)))
            (dvd_pow_self q2 (n := a2) (by omega))
          simpa [mul_assoc] using this
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_left h1 _) _) _) _
      have h315_12_lt : 315 * q1 * q2 < n := by
        have hle : 315 * q1 * q2 * q3 ≤ n := by
          rw [hn_eq]
          have h1 := pow_ge_base ha1 (q := q1); have h2 := pow_ge_base ha2 (q := q2)
          have h3 := pow_ge_base ha3 (q := q3)
          have h4 := Nat.one_le_pow a4 q4 hq4.pos; have h5 := Nat.one_le_pow a5 q5 hq5.pos
          have h6 := Nat.one_le_pow a6 q6 hq6.pos
          have : 315 * q1 * q2 * q3 * 1 * 1 * 1 ≤
              315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 :=
            mul7_le le_rfl h1 h2 h3 h4 h5 h6
          linarith
        exact lt_of_lt_of_le (lt_mul_of_one_lt_right (Nat.mul_pos (Nat.mul_pos (by norm_num) hq1.pos) hq2.pos) hq3.one_lt) hle
      intro x hx
      simp only [S0Finset, Finset.mem_union] at hx
      have hxd : x ∣ 315 * q1 * q2 := by
        rcases hx with (h0 | h1) | h2
        · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.mem_divisors.mp h0).1 q1) q2
        · rcases Finset.mem_image.mp h1 with ⟨y, hy, rfl⟩
          exact dvd_mul_of_dvd_left (mul_comm q1 y ▸ mul_dvd_mul_right (Nat.mem_divisors.mp hy).1 q1) q2
        · rcases Finset.mem_image.mp h2 with ⟨y, hy, rfl⟩
          have h1 : q2 * y ∣ 315 * q2 := by simpa [mul_comm] using mul_dvd_mul_right (Nat.mem_divisors.mp hy).1 q2
          exact dvd_trans h1 ⟨q1, by ring⟩
      exact Nat.mem_properDivisors.mpr ⟨dvd_trans hxd h315_12_dvd,
        lt_of_le_of_lt (Nat.le_of_dvd (Nat.mul_pos (Nat.mul_pos (by norm_num) hq1.pos) hq2.pos) hxd) h315_12_lt⟩
    exact hnotpp (pseudoperfect_of_sum_eq_delta C.hn_pos hab (Finset.Subset.trans hT hS0_sub) hTsum)
  have hhi_cap : hiChk q1 q2 ≤ 11500 := by
    have := hnarrow.2.2.1; simp only [hiChk]; split_ifs <;> omega
  have hδ_mem : sigma 1 n - 2 * n ∈ getMiss2From q1 q2 (getMiss1 q1) :=
    mem_getMiss2From hnarrow.1 hnarrow.2.1 hhi_cap hmod12 hnhit2
  have hsc : SuffixComplete 311 primesList :=
    ⟨primesList_sorted, primesList_bounds, fun p hp h1 h2 => mem_primesList_of_prime hp h1 h2⟩
  exact checkQ1List_sound C hnarrow.2.2.1 hδ_mem 311 primesList hsc h311 checkAllQ1_true

/- ### Part 8: Factorization Extraction and Main Theorem `H3` -/

private lemma mod12_eq_6_of_odd_3dvd {n s : ℕ}
    (h2n : 2 * n < s) (h12 : 12 ∣ s) (hodd : Odd n) (h3 : 3 ∣ n) :
    (s - 2 * n) % 12 = 6 := by
  rcases h12 with ⟨A, rfl⟩
  rcases hodd with ⟨k, rfl⟩
  rcases h3 with ⟨m, hm⟩
  omega

private lemma h3_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1.H3 := by
  intro n hn_lt hodd hab hdef h3_dvd hcard h5_dvd hv3_lo _hv3_hi _hv3_mod h7_dvd
  have hn_pos : 0 < n := by
    by_contra h0; have : n = 0 := by omega
    subst this; exact (Nat.not_odd_zero) hodd
  have hn_ne0 : n ≠ 0 := Nat.ne_of_gt hn_pos
  have h3_mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h3_dvd, hn_ne0⟩
  have h5_mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h5_dvd, hn_ne0⟩
  have h7_mem : 7 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h7_dvd, hn_ne0⟩
  have hpf_le3 : ∀ m a b c, m = 3 ^ a * 5 ^ b * 7 ^ c → m.primeFactors.card ≤ 3 := by
    intro m a b c hm
    have hsub : m.primeFactors ⊆ {3, 5, 7} := by
      intro p hp
      rcases Nat.mem_primeFactors.mp hp with ⟨hpr, hdvd, _⟩
      rw [hm] at hdvd
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hpr.dvd_mul.mp hdvd with h1 | h7
      · rcases hpr.dvd_mul.mp h1 with h3 | h5
        · left; exact (Nat.prime_dvd_prime_iff_eq hpr (by norm_num)).mp (hpr.dvd_of_dvd_pow h3)
        · right; left; exact (Nat.prime_dvd_prime_iff_eq hpr (by norm_num)).mp (hpr.dvd_of_dvd_pow h5)
      · right; right; exact (Nat.prime_dvd_prime_iff_eq hpr (by norm_num)).mp (hpr.dvd_of_dvd_pow h7)
    calc m.primeFactors.card ≤ ({3, 5, 7} : Finset ℕ).card := Finset.card_le_card hsub
      _ ≤ 3 := by decide
  -- v_3(n) = 2 (since 945 = 3^3*5*7 is abundant)
  have hv3_eq : n.factorization 3 = 2 := by
    by_contra hne
    have hge3 : 3 ≤ n.factorization 3 := by omega
    have h27 : 3 ^ 3 ∣ n := dvd_trans (Nat.pow_dvd_pow 3 hge3) (Nat.ordProj_dvd n 3)
    have h945_dvd : 945 ∣ n := by
      have h1 : (27 : ℕ).Coprime 5 := by decide
      have h2 : (27 * 5 : ℕ).Coprime 7 := by decide
      have h135 : 27 * 5 ∣ n := h1.mul_dvd_of_dvd_of_dvd h27 h5_dvd
      have h945 : 27 * 5 * 7 ∣ n := h2.mul_dvd_of_dvd_of_dvd h135 h7_dvd
      simpa using h945
    have h945_ne : 945 ≠ n := by
      intro heq; subst heq
      have hle := hpf_le3 945 3 1 1 (by norm_num)
      omega
    have h945_lt : 945 < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos h945_dvd) h945_ne
    have h945_def := (deficient_iff_sigma_lt_two_mul (by norm_num : 0 < 945)).mp
      (hdef 945 (Nat.mem_properDivisors.mpr ⟨h945_dvd, h945_lt⟩))
    rw [sigma_945] at h945_def; omega
  -- v_5(n) = 1 (since 1575 = 3^2*5^2*7 is abundant)
  have hv5_ge1 : 1 ≤ n.factorization 5 :=
    Nat.Prime.factorization_pos_of_dvd (by norm_num) hn_ne0 h5_dvd
  have hv5_eq : n.factorization 5 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ n.factorization 5 := by omega
    have h9 : 3 ^ 2 ∣ n := hv3_eq ▸ Nat.ordProj_dvd n 3
    have h25 : 5 ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow 5 hge2) (Nat.ordProj_dvd n 5)
    have h1575_dvd : 1575 ∣ n := by
      have h1 : (9 : ℕ).Coprime 25 := by decide
      have h2 : (9 * 25 : ℕ).Coprime 7 := by decide
      have h225 : 9 * 25 ∣ n := h1.mul_dvd_of_dvd_of_dvd h9 h25
      have h1575 : 9 * 25 * 7 ∣ n := h2.mul_dvd_of_dvd_of_dvd h225 h7_dvd
      simpa using h1575
    have h1575_ne : 1575 ≠ n := by
      intro heq; subst heq
      have hle := hpf_le3 1575 2 2 1 (by norm_num)
      omega
    have h1575_lt : 1575 < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos h1575_dvd) h1575_ne
    have h1575_def := (deficient_iff_sigma_lt_two_mul (by norm_num : 0 < 1575)).mp
      (hdef 1575 (Nat.mem_properDivisors.mpr ⟨h1575_dvd, h1575_lt⟩))
    rw [sigma_1575] at h1575_def; omega
  -- v_7(n) = 1 (since 2205 = 3^2*5*7^2 is abundant)
  have hv7_ge1 : 1 ≤ n.factorization 7 :=
    Nat.Prime.factorization_pos_of_dvd (by norm_num) hn_ne0 h7_dvd
  have hv7_eq : n.factorization 7 = 1 := by
    by_contra hne
    have hge2 : 2 ≤ n.factorization 7 := by omega
    have h9 : 3 ^ 2 ∣ n := hv3_eq ▸ Nat.ordProj_dvd n 3
    have h49 : 7 ^ 2 ∣ n := dvd_trans (Nat.pow_dvd_pow 7 hge2) (Nat.ordProj_dvd n 7)
    have h2205_dvd : 2205 ∣ n := by
      have h1 : (9 : ℕ).Coprime 5 := by decide
      have h2 : (9 * 5 : ℕ).Coprime 49 := by decide
      have h45 : 9 * 5 ∣ n := h1.mul_dvd_of_dvd_of_dvd h9 h5_dvd
      have h2205 : 9 * 5 * 49 ∣ n := h2.mul_dvd_of_dvd_of_dvd h45 h49
      simpa using h2205
    have h2205_ne : 2205 ≠ n := by
      intro heq; subst heq
      have hle := hpf_le3 2205 2 1 2 (by norm_num)
      omega
    have h2205_lt : 2205 < n := lt_of_le_of_ne (Nat.le_of_dvd hn_pos h2205_dvd) h2205_ne
    have h2205_def := (deficient_iff_sigma_lt_two_mul (by norm_num : 0 < 2205)).mp
      (hdef 2205 (Nat.mem_properDivisors.mpr ⟨h2205_dvd, h2205_lt⟩))
    rw [sigma_2205] at h2205_def; omega
  -- Extract the 6 remaining primes q1 < q2 < q3 < q4 < q5 < q6 via Finset.sort
  set S_rem := ((n.primeFactors.erase 3).erase 5).erase 7
  have hcard_rem : S_rem.card = 6 := by
    have h5_in : 5 ∈ n.primeFactors.erase 3 := Finset.mem_erase.mpr ⟨by norm_num, h5_mem⟩
    have h7_in : 7 ∈ (n.primeFactors.erase 3).erase 5 :=
      Finset.mem_erase.mpr ⟨by norm_num, Finset.mem_erase.mpr ⟨by norm_num, h7_mem⟩⟩
    have c1 := Finset.card_erase_of_mem h3_mem
    have c2 := Finset.card_erase_of_mem h5_in
    have c3 := Finset.card_erase_of_mem h7_in
    simp only [S_rem]
    rw [c3, c2, c1, hcard]
  set L := S_rem.sort (· ≤ ·)
  have hL_len : L.length = 6 := by rw [Finset.length_sort]; exact hcard_rem
  have hL_nd : L.Nodup := Finset.sort_nodup S_rem (· ≤ ·)
  have hL_sorted : L.Pairwise (· ≤ ·) := Finset.pairwise_sort S_rem (· ≤ ·)
  have hL_mem : ∀ x, x ∈ L ↔ x ∈ S_rem := fun x => Finset.mem_sort (· ≤ ·)
  rcases List.length_eq_succ_iff.mp hL_len with ⟨q1, L1, hL0, hL1_len⟩
  rcases List.length_eq_succ_iff.mp hL1_len with ⟨q2, L2, hL1, hL2_len⟩
  rcases List.length_eq_succ_iff.mp hL2_len with ⟨q3, L3, hL2, hL3_len⟩
  rcases List.length_eq_succ_iff.mp hL3_len with ⟨q4, L4, hL3, hL4_len⟩
  rcases List.length_eq_succ_iff.mp hL4_len with ⟨q5, L5, hL4, hL5_len⟩
  rcases List.length_eq_succ_iff.mp hL5_len with ⟨q6, L6, hL5, hL6_len⟩
  have hL6 : L6 = [] := List.eq_nil_of_length_eq_zero hL6_len
  have hL_eq : L = [q1, q2, q3, q4, q5, q6] := by
    rw [← hL0, ← hL1, ← hL2, ← hL3, ← hL4, ← hL5, hL6]
  rw [hL_eq] at hL_nd hL_sorted
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hL_nd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false] at hL_sorted
  have h12 : q1 < q2 := lt_of_le_of_ne (hL_sorted.1 q2 (Or.inl rfl)) hL_nd.1.1
  have h23 : q2 < q3 := lt_of_le_of_ne (hL_sorted.2.1 q3 (Or.inl rfl)) hL_nd.2.1.1
  have h34 : q3 < q4 := lt_of_le_of_ne (hL_sorted.2.2.1 q4 (Or.inl rfl)) hL_nd.2.2.1.1
  have h45 : q4 < q5 := lt_of_le_of_ne (hL_sorted.2.2.2.1 q5 (Or.inl rfl)) hL_nd.2.2.2.1.1
  have h56 : q5 < q6 := lt_of_le_of_ne (hL_sorted.2.2.2.2.1 q6 rfl) hL_nd.2.2.2.2.1
  have hmem_rem : ∀ q ∈ ([q1, q2, q3, q4, q5, q6] : List ℕ), q ∈ S_rem := fun q hq =>
    (hL_mem q).mp (hL_eq.symm ▸ hq)
  have hprime_and_ne : ∀ q ∈ S_rem, q.Prime ∧ q ∣ n ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ≠ 5 ∧ q ≠ 7 := by
    intro q hq
    simp only [S_rem, Finset.mem_erase, Nat.mem_primeFactors] at hq
    refine ⟨hq.2.2.2.1, hq.2.2.2.2.1, ?_, hq.2.2.1, hq.2.1, hq.1⟩
    intro heq; subst heq
    exact Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr hq.2.2.2.2.1)
  have hq1_info := hprime_and_ne q1 (hmem_rem q1 (by simp))
  have hq2_info := hprime_and_ne q2 (hmem_rem q2 (by simp))
  have hq3_info := hprime_and_ne q3 (hmem_rem q3 (by simp))
  have hq4_info := hprime_and_ne q4 (hmem_rem q4 (by simp))
  have hq5_info := hprime_and_ne q5 (hmem_rem q5 (by simp))
  have hq6_info := hprime_and_ne q6 (hmem_rem q6 (by simp))
  have hq1 := hq1_info.1; have hq2 := hq2_info.1; have hq3 := hq3_info.1
  have hq4 := hq4_info.1; have hq5 := hq5_info.1; have hq6 := hq6_info.1
  -- Set exponents a1..a6
  set a1 := n.factorization q1; set a2 := n.factorization q2; set a3 := n.factorization q3
  set a4 := n.factorization q4; set a5 := n.factorization q5; set a6 := n.factorization q6
  have ha1 : 1 ≤ a1 := hq1.factorization_pos_of_dvd hn_ne0 hq1_info.2.1
  have ha2 : 1 ≤ a2 := hq2.factorization_pos_of_dvd hn_ne0 hq2_info.2.1
  have ha3 : 1 ≤ a3 := hq3.factorization_pos_of_dvd hn_ne0 hq3_info.2.1
  have ha4 : 1 ≤ a4 := hq4.factorization_pos_of_dvd hn_ne0 hq4_info.2.1
  have ha5 : 1 ≤ a5 := hq5.factorization_pos_of_dvd hn_ne0 hq5_info.2.1
  have ha6 : 1 ≤ a6 := hq6.factorization_pos_of_dvd hn_ne0 hq6_info.2.1
  -- Product decomposition n = 315 * q1^a1 * ... * q6^a6
  have hpf_eq : n.primeFactors = {3, 5, 7, q1, q2, q3, q4, q5, q6} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x = 3
      · subst hx3; simp
      by_cases hx5 : x = 5
      · subst hx5; simp
      by_cases hx7 : x = 7
      · subst hx7; simp
      have hx_rem : x ∈ S_rem := by
        simp only [S_rem, Finset.mem_erase]; exact ⟨hx7, hx5, hx3, hx⟩
      have hxL : x ∈ ([q1, q2, q3, q4, q5, q6] : List ℕ) := hL_eq ▸ (hL_mem x).mpr hx_rem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxL
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hxL with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · intro hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact h3_mem
      · exact h5_mem
      · exact h7_mem
      · exact Nat.mem_primeFactors.mpr ⟨hq1, hq1_info.2.1, hn_ne0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq2, hq2_info.2.1, hn_ne0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq3, hq3_info.2.1, hn_ne0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq4, hq4_info.2.1, hn_ne0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq5, hq5_info.2.1, hn_ne0⟩
      · exact Nat.mem_primeFactors.mpr ⟨hq6, hq6_info.2.1, hn_ne0⟩
  have hq1_gt7 : 11 ≤ q1 := by
    have := hq1.two_le
    rcases hq1_info.2.2 with ⟨hne2, hne3, hne5, hne7⟩
    have hne4 : q1 ≠ 4 := fun h => by subst h; exact absurd hq1 (by norm_num)
    have hne6 : q1 ≠ 6 := fun h => by subst h; exact absurd hq1 (by norm_num)
    have hne8 : q1 ≠ 8 := fun h => by subst h; exact absurd hq1 (by norm_num)
    have hne9 : q1 ≠ 9 := fun h => by subst h; exact absurd hq1 (by norm_num)
    have hne10 : q1 ≠ 10 := fun h => by subst h; exact absurd hq1 (by norm_num)
    omega
  have hn_eq : n = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
    have hprod : ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
      rw [← Nat.prod_factorization_eq_prod_primeFactors, Nat.prod_factorization_pow_eq_self hn_ne0]
    rw [hpf_eq] at hprod
    repeat rw [Finset.prod_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; omega)] at hprod
    rw [Finset.prod_singleton, hv3_eq, hv5_eq, hv7_eq] at hprod
    calc n = 3 ^ 2 * (5 ^ 1 * (7 ^ 1 * (q1 ^ a1 * (q2 ^ a2 * (q3 ^ a3 * (q4 ^ a4 * (q5 ^ a5 * q6 ^ a6))))))) := hprod.symm
      _ = 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by ring
  -- q1 >= 107 (since 315 * q1 is a proper deficient divisor)
  have hcop_315_q1 : (315 : ℕ).Coprime q1 := by
    apply (hq1.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have h315' : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315'] at hd
    rcases hq1.dvd_mul.mp hd with h1 | h7
    · rcases hq1.dvd_mul.mp h1 with h2 | h5
      · rcases hq1.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hq1_107 : 107 ≤ q1 := by
    have h315q1_dvd : 315 * q1 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (mul_dvd_mul_left 315 (dvd_pow_self q1 (by omega))) _) _) _) _) _
    have h315q1_lt : 315 * q1 < n := by
      rw [hn_eq]
      have h1 := pow_ge_base ha1 (q := q1)
      have h2 := pow_ge_base ha2 (q := q2)
      have hrest : 1 ≤ q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 :=
        Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos hq3.pos) (Nat.pow_pos hq4.pos))
          (Nat.pow_pos hq5.pos)) (Nat.pow_pos hq6.pos)
      have hle : 315 * q1 * q2 * 1 ≤ 315 * q1 ^ a1 * q2 ^ a2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) :=
        mul4_le le_rfl h1 h2 hrest
      have hle' : 315 * q1 * q2 ≤ 315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by
        have hmul : 315 * q1 ^ a1 * q2 ^ a2 * (q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6) =
            315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5 * q6 ^ a6 := by ring
        linarith
      exact lt_of_lt_of_le (lt_mul_of_one_lt_right (by positivity) hq2.one_lt) hle'
    have hdef1 := (deficient_iff_sigma_lt_two_mul (by positivity : 0 < 315 * q1)).mp
      (hdef (315 * q1) (Nat.mem_properDivisors.mpr ⟨h315q1_dvd, h315q1_lt⟩))
    have hsq1 : sigma 1 q1 = q1 + 1 := by
      simpa [pow_one, geomSum] using sigma_prime_pow_eq_geomSum hq1 1
    rw [sigma_mul_of_coprime hcop_315_q1, sigma_315, hsq1] at hdef1
    have h105 : 105 ≤ q1 := by omega
    have h105ne : q1 ≠ 105 := fun h => by subst h; exact absurd hq1 (by norm_num)
    have h106ne : q1 ≠ 106 := fun h => by subst h; exact absurd hq1 (by norm_num)
    omega
  -- Formula for sigma 1 n
  have hcop315 : ∀ {p : ℕ}, p.Prime → 107 ≤ p → (315 : ℕ).Coprime p := by
    intro p hp hp107
    apply (hp.coprime_iff_not_dvd.mpr _).symm
    intro hd
    have h315' : (315 : ℕ) = 3 * 3 * 5 * 7 := by norm_num
    rw [h315'] at hd
    rcases hp.dvd_mul.mp hd with h1 | h7
    · rcases hp.dvd_mul.mp h1 with h2 | h5
      · rcases hp.dvd_mul.mp h2 with h3 | h3
        · have := Nat.le_of_dvd (by norm_num) h3; omega
        · have := Nat.le_of_dvd (by norm_num) h3; omega
      · have := Nat.le_of_dvd (by norm_num) h5; omega
    · have := Nat.le_of_dvd (by norm_num) h7; omega
  have hcop_pp : ∀ {a b : ℕ}, a.Prime → b.Prime → a < b → ∀ e1 e2, (a ^ e1).Coprime (b ^ e2) :=
    fun ha hb hlt e1 e2 => coprime_prime_pow_of_lt ha hb hlt e1 e2
  have hsig_eq : sigma 1 n = 624 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 *
      geomSum q4 a4 * geomSum q5 a5 * geomSum q6 a6 := by
    rw [hn_eq]
    have c1 : (315 : ℕ).Coprime (q1 ^ a1) := (hcop315 hq1 hq1_107).pow_right a1
    have c2 : (315 * q1 ^ a1).Coprime (q2 ^ a2) :=
      ((hcop315 hq2 (by omega)).pow_right a2).mul_left (hcop_pp hq1 hq2 h12 a1 a2)
    have c3 : (315 * q1 ^ a1 * q2 ^ a2).Coprime (q3 ^ a3) :=
      (((hcop315 hq3 (by omega)).pow_right a3).mul_left
        (hcop_pp hq1 hq3 (by omega) a1 a3)).mul_left (hcop_pp hq2 hq3 h23 a2 a3)
    have c4 : (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3).Coprime (q4 ^ a4) :=
      ((((hcop315 hq4 (by omega)).pow_right a4).mul_left
        (hcop_pp hq1 hq4 (by omega) a1 a4)).mul_left
        (hcop_pp hq2 hq4 (by omega) a2 a4)).mul_left (hcop_pp hq3 hq4 h34 a3 a4)
    have c5 : (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4).Coprime (q5 ^ a5) :=
      (((((hcop315 hq5 (by omega)).pow_right a5).mul_left
        (hcop_pp hq1 hq5 (by omega) a1 a5)).mul_left
        (hcop_pp hq2 hq5 (by omega) a2 a5)).mul_left
        (hcop_pp hq3 hq5 (by omega) a3 a5)).mul_left (hcop_pp hq4 hq5 h45 a4 a5)
    have c6 : (315 * q1 ^ a1 * q2 ^ a2 * q3 ^ a3 * q4 ^ a4 * q5 ^ a5).Coprime (q6 ^ a6) :=
      ((((((hcop315 hq6 (by omega)).pow_right a6).mul_left
        (hcop_pp hq1 hq6 (by omega) a1 a6)).mul_left
        (hcop_pp hq2 hq6 (by omega) a2 a6)).mul_left
        (hcop_pp hq3 hq6 (by omega) a3 a6)).mul_left
        (hcop_pp hq4 hq6 (by omega) a4 a6)).mul_left (hcop_pp hq5 hq6 h56 a5 a6)
    rw [sigma_mul_of_coprime c6, sigma_mul_of_coprime c5, sigma_mul_of_coprime c4,
        sigma_mul_of_coprime c3, sigma_mul_of_coprime c2, sigma_mul_of_coprime c1, sigma_315,
        sigma_prime_pow_eq_geomSum hq1, sigma_prime_pow_eq_geomSum hq2,
        sigma_prime_pow_eq_geomSum hq3, sigma_prime_pow_eq_geomSum hq4,
        sigma_prime_pow_eq_geomSum hq5, sigma_prime_pow_eq_geomSum hq6]
  -- δ % 12 = 6 (so δ >= 6)
  have hmod12 : (sigma 1 n - 2 * n) % 12 = 6 := by
    have h2n : 2 * n < sigma 1 n := (abundant_iff_two_mul_lt_sigma hn_pos).mp hab
    have h12sig : 12 ∣ sigma 1 n := by
      rw [hsig_eq]
      exact ⟨52 * geomSum q1 a1 * geomSum q2 a2 * geomSum q3 a3 * geomSum q4 a4 *
        geomSum q5 a5 * geomSum q6 a6, by ring⟩
    exact mod12_eq_6_of_odd_3dvd h2n h12sig hodd h3_dvd
  -- Route by q1: [107, 307], [311, 613], or >= 617
  by_cases h307 : q1 ≤ 307
  · exact close_107_307 hn_lt hab hdef hq1 hq2 hq3 hq4 hq5 hq6
      hq1_107 h307 h12 h23 h34 h45 h56 ha1 ha2 ha3 ha4 ha5 ha6 hn_eq (by omega)
  by_cases h613 : q1 ≤ 613
  · have h311 : 311 ≤ q1 := prime_ge_of_comp 308 hq1 (by norm_num) (by omega) (by decide)
    exact close_311_613 hn_lt hab hdef hq1 hq2 hq3 hq4 hq5 hq6
      h311 h613 h12 h23 h34 h45 h56 ha1 ha2 ha3 ha4 ha5 ha6 hn_eq hsig_eq hmod12
  · have h617 : 617 ≤ q1 := prime_ge_of_comp 614 hq1 (by norm_num) (by omega) (by decide)
    exact (close_ge617 hab hq1 hq2 hq3 hq4 hq5 hq6 h617 h12 h23 h34 h45 h56 hn_eq hsig_eq).elim

end Erdos470OddWeird315H3

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H4_R2_H4_R1_H1_R1_H4_R1.H3 :=
  Erdos470OddWeird315H3.h3_proof

