import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2

/-!
# Exponent divisibility and Graham-weight reduction for the z = 257 leaf

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1` (bounding
`padicValNat 2 n` when `257` is the unique repeated odd prime of a unitary perfect
number `n`, `padicValNat 2 n % 16 = 8`, and `n.factorization 257` is even).

Proved unconditionally here for every such `n`:
1. `exp_div_64`: `64 ∣ n.factorization 257` via five modular crashes of `1 + 257 ^ d`:
   `25 ∣ 1 + 257 ^ 2`, `17 ∣ 1 + 257 ^ 4` (`9 ∣ 18`), `193 ∣ 1 + 257 ^ 8` (`97 ∣ 194`,
   `49 ∣ 98`), `97 ∣ 1 + 257 ^ 16` (`49 ∣ 98`), and `65537 ∣ 1 + 257 ^ 32` (`9 ∣ 65538`).
2. For `padicValNat 2 n ≥ 10`:
   - `3 ∈ P` (closing `3 ∉ P` by `case_top3L`),
   - the unique simple-prime consumer `p0 ∈ P` of `3` must be `p0 = 5` (closing
     `23 ≤ p0` and `p0 = 11` each in a single `master_leaf` call with unconditional
     weights at `7`, `13`, `31`, `61`, `127`),
   - `7 ∈ P` (closing `7 ∉ P` by `master_leaf`),
   - every other prime factor of `n` is `1 (mod 3)`, and when `13 ∣ n`, every prime
     factor outside `{2, 3, 5, 7, 13, 257}` is at least `67` (`S_abund`).

This splits `H1` cleanly into three mutually exclusive subcases on `(13 ∣ n, 19 ∣ n)`:
- `H1`: `13 ∣ n` (with `{3, 5, 7, 13} ⊆ n.primeFactors`, `64 ∣ e`, and all other primes `≥ 67`),
- `H2`: `¬ 13 ∣ n` and `¬ 19 ∣ n` (with `{3, 5, 7} ⊆ n.primeFactors`, `64 ∣ e`, all other primes `1 mod 3`),
- `H3`: `¬ 13 ∣ n` and `19 ∣ n` (the `{3, 5, 7, 19}` branch containing the `223`-family).

Credit: @edwardmcmurray
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (zleaf_bound zleaf_form filter_mem_singleton B_nonneg)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2 (master_leaf case_top3L zmass_257)

/-- Case `13 ∣ n`: `{3, 5, 7, 13} ⊆ n.primeFactors`, `64 ∣ v_257(n)`, and every other prime
factor of `n` is at least `67`. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 64 ∣ n.factorization 257 →
    ({3, 5, 7, 13} : Finset ℕ) ⊆ n.primeFactors →
    (∀ p ∈ n.primeFactors, p ∈ ({2, 3, 5, 7, 13, 257} : Finset ℕ) ∨ 67 ≤ p) →
    padicValNat 2 n ≤ A

/-- Case `¬ 13 ∣ n` and `¬ 19 ∣ n`: `{3, 5, 7} ⊆ n.primeFactors`, `64 ∣ v_257(n)`, and every
prime factor outside `{2, 3, 5, 257}` is `1 (mod 3)`. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 64 ∣ n.factorization 257 →
    ({3, 5, 7} : Finset ℕ) ⊆ n.primeFactors →
    ¬ 13 ∣ n → ¬ 19 ∣ n →
    (∀ p ∈ n.primeFactors, p ∈ ({2, 3, 5, 257} : Finset ℕ) ∨ p % 3 = 1) →
    padicValNat 2 n ≤ A

/-- Case `¬ 13 ∣ n` and `19 ∣ n`: `{3, 5, 7, 19} ⊆ n.primeFactors`, `64 ∣ v_257(n)`, and every
prime factor outside `{2, 3, 5, 257}` is `1 (mod 3)`. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → 64 ∣ n.factorization 257 →
    ({3, 5, 7, 19} : Finset ℕ) ⊆ n.primeFactors →
    ¬ 13 ∣ n →
    (∀ p ∈ n.primeFactors, p ∈ ({2, 3, 5, 257} : Finset ℕ) ∨ p % 3 = 1) →
    padicValNat 2 n ≤ A

lemma odd_multiple_div (x d k : ℕ) : 1 + x ^ d ∣ 1 + x ^ (d * (2 * k + 1)) := by
  have h := Odd.nat_add_dvd_pow_add_pow (x ^ d) 1 (show Odd (2 * k + 1) from ⟨k, rfl⟩)
  simpa [pow_mul, add_comm] using h

private lemma dvd_one_add_257_pow16 : 97 ∣ 1 + 257 ^ 16 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h : ((1 + 257 ^ 16 : ℕ) : ZMod 97) = 1 + (257 : ZMod 97) ^ 16 := by push_cast; rfl
  rw [h]
  decide

private lemma dvd_one_add_257_pow32 : 65537 ∣ 1 + 257 ^ 32 := by
  rw [← ZMod.natCast_eq_zero_iff]
  have h1 : (257 : ZMod 65537) ^ 2 = (2 : ZMod 65537) ^ 9 := by decide
  have h2 : (2 : ZMod 65537) ^ 16 = -1 := by decide
  have hcast : ((1 + 257 ^ 32 : ℕ) : ZMod 65537) = 1 + (257 : ZMod 65537) ^ 32 := by
    push_cast; rfl
  rw [hcast, show (257 : ZMod 65537) ^ 32 = ((257 : ZMod 65537) ^ 2) ^ 16 by ring, h1,
    show ((2 : ZMod 65537) ^ 9) ^ 16 = ((2 : ZMod 65537) ^ 16) ^ 9 by ring, h2]
  norm_num

private lemma double_dvd_of_not_odd_mul {e d : ℕ} (hd : d ∣ e)
    (hodd : ∀ k, e ≠ d * (2 * k + 1)) : 2 * d ∣ e := by
  obtain ⟨q, rfl⟩ := hd
  rcases Nat.even_or_odd q with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨k, by ring⟩
  · exact absurd rfl (hodd k)

/-- For the `z = 257` leaf with even exponent `e = n.factorization 257`, `64 ∣ e`. -/
theorem exp_div_64 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 257 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 257 ^ e * ∏ p ∈ P, p)
    (he : Even e) : 64 ∣ e := by
  have hz : Nat.Prime 257 := by norm_num
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ e → c ∈ ({257} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  obtain ⟨S1, -, -, -, -, S4b, S6, -⟩ := facts (N := {257}) hP hK E
  have h2e : 2 ∣ e := by obtain ⟨k, rfl⟩ := he; exact ⟨k, by ring⟩
  have h4e : 4 ∣ e := double_dvd_of_not_odd_mul h2e fun k hk => by
    have hd25 : 5 * 5 ∣ 1 + 257 ^ e := by
      rw [hk]
      exact (show 5 * 5 ∣ 1 + 257 ^ 2 by decide).trans (odd_multiple_div 257 2 k)
    exact S_sq (N := {257}) hP hK E (by norm_num) (by norm_num) (by decide)
      ((hd25.mul_left _).mul_right _)
  have h8e : 8 ∣ e := double_dvd_of_not_odd_mul h4e fun k hk => by
    have hd17 : 17 ∣ 1 + 257 ^ e := by
      rw [hk]
      exact (show 17 ∣ 1 + 257 ^ 4 by decide).trans (odd_multiple_div 257 4 k)
    have h17P : 17 ∈ P := S6 17 (by norm_num) (by norm_num) (by decide) hd17
    exact S4b 3 (by norm_num) (by norm_num) (by decide) 17 h17P (by norm_num)
  have h16e : 16 ∣ e := double_dvd_of_not_odd_mul h8e fun k hk => by
    have hd193 : 193 ∣ 1 + 257 ^ e := by
      rw [hk]
      exact (show 193 ∣ 1 + 257 ^ 8 by decide).trans (odd_multiple_div 257 8 k)
    have h193P : 193 ∈ P := S6 193 (by norm_num) (by norm_num) (by decide) hd193
    have h97P : 97 ∈ P := S1 97 (by norm_num) (by norm_num) (by decide) 193 h193P (by norm_num)
    exact S4b 7 (by norm_num) (by norm_num) (by decide) 97 h97P (by norm_num)
  have h32e : 32 ∣ e := double_dvd_of_not_odd_mul h16e fun k hk => by
    have hd97 : 97 ∣ 1 + 257 ^ e := by
      rw [hk]
      exact dvd_one_add_257_pow16.trans (odd_multiple_div 257 16 k)
    have h97P : 97 ∈ P := S6 97 (by norm_num) (by norm_num) (by decide) hd97
    exact S4b 7 (by norm_num) (by norm_num) (by decide) 97 h97P (by norm_num)
  exact double_dvd_of_not_odd_mul h32e fun k hk => by
    have hd65537 : 65537 ∣ 1 + 257 ^ e := by
      rw [hk]
      exact dvd_one_add_257_pow32.trans (odd_multiple_div 257 32 k)
    have h65537P : 65537 ∈ P := S6 65537 (by norm_num) (by norm_num) (by decide) hd65537
    exact S4b 3 (by norm_num) (by norm_num) (by decide) 65537 h65537P (by norm_num)

private lemma child_5_ge_19 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 5 ∣ p + 1) : 19 ≤ p := by
  by_contra hlt
  have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
  have h10 : 10 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h10
  have hj1 : j = 1 := by omega
  subst hj1
  obtain rfl : p = 9 := by omega
  norm_num at hp

private lemma child_7_eq_13_or_ge_181 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (h7 : 7 ∣ p + 1)
    (h3 : ¬ 3 ∣ p + 1) (h5 : ¬ 5 ∣ p + 1) (h49 : ¬ 7 * 7 ∣ p + 1) : p = 13 ∨ 181 ≤ p := by
  by_cases h13 : p = 13
  · exact Or.inl h13
  · right
    by_contra hlt
    have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
    have h14 : 14 ∣ p + 1 := by omega
    obtain ⟨j, hj⟩ := h14
    have hj13 : j < 13 := by omega
    have hj0 : 0 < j := by omega
    obtain rfl : p = 14 * j - 1 := by omega
    interval_cases j <;> first | omega | (norm_num at hp)

private lemma child_13_ge_103 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 13 ∣ p + 1) : 103 ≤ p := by
  by_contra hlt
  have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
  have h26 : 26 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h26
  have hj4 : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 26 * j - 1 := by omega
  interval_cases j <;> norm_num at hp

private lemma child_61_ge_487 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 61 ∣ p + 1) : 487 ≤ p := by
  by_contra hlt
  have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
  have h122 : 122 ∣ p + 1 := by omega
  obtain ⟨j, hj⟩ := h122
  have hj4 : j < 4 := by omega
  have hj0 : 0 < j := by omega
  obtain rfl : p = 122 * j - 1 := by omega
  interval_cases j <;> norm_num at hp

private lemma child_31_eq_61_or_ge_991 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 31 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 31 ≤ c') : p = 61 ∨ 991 ≤ p := by
  by_cases h61 : p = 61
  · exact Or.inl h61
  · right
    by_contra hlt
    have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
    rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
    · have hi5 : i < 5 := by
        by_contra hcon
        have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | omega | norm_num at hp
    · omega

private lemma child_11_eq_43_or_ge_241 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 11 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 11 ≤ c') : p = 43 ∨ 241 ≤ p := by
  by_cases h43 : p = 43
  · exact Or.inl h43
  · right
    by_contra hlt
    have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
    rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
    · have hi5 : i < 5 := by
        by_contra hcon
        have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> first | omega | norm_num at hp
    · omega

private lemma child_43_ge_687 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 43 ∣ p + 1)
    (hmin : ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → 43 ≤ c') : 687 ≤ p := by
  by_contra hlt
  have h2 : 2 ∣ p + 1 := by rcases hp.eq_two_or_odd with h | h; exact absurd h hp2; omega
  rcases child_cases (by omega) h2 (by norm_num) (by norm_num) hd hmin with ⟨i, hi⟩ | h
  · have hi5 : i < 5 := by
      by_contra hcon
      have : 2 ^ 5 ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    interval_cases i <;> (obtain rfl : p = _ := Nat.succ_injective hi) <;> norm_num at hp
  · omega

/-- If `23 ≤ p0` is the unique consumer of `3` in `P`, then `master_leaf` gives a contradiction. -/
theorem case_p0_ge_23 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    {p0 : ℕ} (hp0P : p0 ∈ P) (hp03 : 3 ∣ p0 + 1) (hp0ge : 23 ≤ p0) : False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ,
      β p = if p = 3 then 4 / 3 * (24 / 22)
      else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
      else if p = 13 then 14 / 13 * (104 / 102)
      else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
      else if p = 61 then 62 / 61 * (488 / 486)
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (24 / 22) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 102) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 61 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e7 e13 e31 e61 e127 => by
    rw [hβ, if_neg e3, if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
    rw [bd p e3 e7 e13 e31 e61 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin_all : ∀ p c, (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      c ≤ 128 → ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → c ≤ c' := fun p c hm hc c' h1 h2 h3 =>
    if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega else hm c' h1 h2 hcN h3
  refine master_leaf hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = p0 := S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp p0 hp0P hd hp03
      rw [b3]; exact step_ge (t := 23) (by norm_num) hp0ge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      rcases child_7_eq_13_or_ge_181 (hP p hp).1 (hP p hp).2 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
          (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp) with rfl | hge
      · rw [b7, b13]; norm_num
      · rw [b7]; exact step_ge (t := 181) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e13 : c = 13
    · subst e13
      have hge := child_13_ge_103 (hP p hp).1 (hP p hp).2 hd
      rw [b13]; exact step_ge (t := 103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      rcases child_31_eq_61_or_ge_991 (hP p hp).1 (hP p hp).2 hd (hmin_all p 31 hmin (by norm_num)) with rfl | hge
      · rw [b31, b61]; norm_num
      · rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge := child_61_ge_487 (hP p hp).1 (hP p hp).2 hd
      rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge := R127 (hP p hp).1 hd (hmin_all p 127 hmin (by norm_num))
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e7 e13 e31 e61 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- If `p0 = 11` is the unique consumer of `3` in `P`, then `master_leaf` gives a contradiction. -/
theorem case_p0_eq_11 {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (h11P : 11 ∈ P) : False := by
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ,
      β p = if p = 3 then 4 / 3 * (12 / 11 * (44 / 43 * (688 / 686)))
      else if p = 11 then 12 / 11 * (44 / 43 * (688 / 686))
      else if p = 43 then 44 / 43 * (688 / 686)
      else if p = 7 then 8 / 7 * (14 / 13 * (104 / 102))
      else if p = 13 then 14 / 13 * (104 / 102)
      else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
      else if p = 61 then 62 / 61 * (488 / 486)
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (12 / 11 * (44 / 43 * (688 / 686))) := by rw [hβ]; norm_num
  have b11 : β 11 = 12 / 11 * (44 / 43 * (688 / 686)) := by rw [hβ]; norm_num
  have b43 : β 43 = 44 / 43 * (688 / 686) := by rw [hβ]; norm_num
  have b7 : β 7 = 8 / 7 * (14 / 13 * (104 / 102)) := by rw [hβ]; norm_num
  have b13 : β 13 = 14 / 13 * (104 / 102) := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 11 → c ≠ 43 → c ≠ 7 → c ≠ 13 → c ≠ 31 → c ≠ 61 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e11 e43 e7 e13 e31 e61 e127 => by
    rw [hβ, if_neg e3, if_neg e11, if_neg e43, if_neg e7, if_neg e13, if_neg e31, if_neg e61, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e11 : p = 11; · subst e11; rw [b11]; norm_num
    by_cases e43 : p = 43; · subst e43; rw [b43]; norm_num
    by_cases e7 : p = 7; · subst e7; rw [b7]; norm_num
    by_cases e13 : p = 13; · subst e13; rw [b13]; norm_num
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
    rw [bd p e3 e11 e43 e7 e13 e31 e61 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin_all : ∀ p c, (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      c ≤ 128 → ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → c ≤ c' := fun p c hm hc c' h1 h2 h3 =>
    if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega else hm c' h1 h2 hcN h3
  refine master_leaf hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 11 := S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 11 h11P hd (by norm_num)
      rw [b3, b11]; norm_num
    by_cases e11 : c = 11
    · subst e11
      rcases child_11_eq_43_or_ge_241 (hP p hp).1 (hP p hp).2 hd (hmin_all p 11 hmin (by norm_num)) with rfl | hge
      · rw [b11, b43]; norm_num
      · rw [b11]; exact step_ge (t := 241) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e43 : c = 43
    · subst e43
      have hge := child_43_ge_687 (hP p hp).1 (hP p hp).2 hd (hmin_all p 43 hmin (by norm_num))
      rw [b43]; exact step_ge (t := 687) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7
      rcases child_7_eq_13_or_ge_181 (hP p hp).1 (hP p hp).2 hd
          (fun h => by have := hmin 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
          (fun h => by have := hmin 5 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) h; omega)
          (S4b 7 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp) with rfl | hge
      · rw [b7, b13]; norm_num
      · rw [b7]; exact step_ge (t := 181) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e13 : c = 13
    · subst e13
      have hge := child_13_ge_103 (hP p hp).1 (hP p hp).2 hd
      rw [b13]; exact step_ge (t := 103) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e31 : c = 31
    · subst e31
      rcases child_31_eq_61_or_ge_991 (hP p hp).1 (hP p hp).2 hd (hmin_all p 31 hmin (by norm_num)) with rfl | hge
      · rw [b31, b61]; norm_num
      · rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge := child_61_ge_487 (hP p hp).1 (hP p hp).2 hd
      rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge := R127 (hP p hp).1 hd (hmin_all p 127 hmin (by norm_num))
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e11 e43 e7 e13 e31 e61 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- If `5 ∈ P` consumes `3` and `7 ∉ P`, then `master_leaf` gives a contradiction. -/
theorem case_seven_not_mem {m K K' : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hN : ∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (hKK : K ≤ K' ∧ ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 2101 / 2097)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (h5P : 5 ∈ P) (h7not : 7 ∉ P) : False := by
  obtain ⟨-, -, S2, -, -, -, -, -⟩ := facts hP hK E
  obtain ⟨β, hβ⟩ : ∃ β : ℕ → ℚ, ∀ p : ℕ,
      β p = if p = 3 then 4 / 3 * (6 / 5 * (20 / 18))
      else if p = 5 then 6 / 5 * (20 / 18)
      else if p = 7 then 1
      else if p = 31 then 32 / 31 * (62 / 61 * (488 / 486))
      else if p = 61 then 62 / 61 * (488 / 486)
      else if p = 127 then 128 / 127 * (32258 / 32256)
      else ((p : ℚ) + 1) / ((p : ℚ) - 1) := ⟨_, fun _ => rfl⟩
  have b3 : β 3 = 4 / 3 * (6 / 5 * (20 / 18)) := by rw [hβ]; norm_num
  have b5 : β 5 = 6 / 5 * (20 / 18) := by rw [hβ]; norm_num
  have b7 : β 7 = 1 := by rw [hβ]; norm_num
  have b31 : β 31 = 32 / 31 * (62 / 61 * (488 / 486)) := by rw [hβ]; norm_num
  have b61 : β 61 = 62 / 61 * (488 / 486) := by rw [hβ]; norm_num
  have b127 : β 127 = 128 / 127 * (32258 / 32256) := by rw [hβ]; norm_num
  have bd : ∀ c : ℕ, c ≠ 3 → c ≠ 5 → c ≠ 7 → c ≠ 31 → c ≠ 61 → c ≠ 127 →
      β c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := fun c e3 e5 e7 e31 e61 e127 => by
    rw [hβ, if_neg e3, if_neg e5, if_neg e7, if_neg e31, if_neg e61, if_neg e127]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases e3 : p = 3; · subst e3; rw [b3]; norm_num
    by_cases e5 : p = 5; · subst e5; rw [b5]; norm_num
    by_cases e7 : p = 7; · subst e7; exact absurd hp h7not
    by_cases e31 : p = 31; · subst e31; rw [b31]; norm_num
    by_cases e61 : p = 61; · subst e61; rw [b61]; norm_num
    by_cases e127 : p = 127; · subst e127; rw [b127]; norm_num
    rw [bd p e3 e5 e7 e31 e61 e127]; exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  have hmin_all : ∀ p c, (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ N → c' ∣ p + 1 → c ≤ c') →
      c ≤ 128 → ∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∣ p + 1 → c ≤ c' := fun p c hm hc c' h1 h2 h3 =>
    if hcN : c' ∈ N then by have := (hN c' hcN).2.1; omega else hm c' h1 h2 hcN h3
  refine master_leaf hP hN hK hKK E hm β hB ?_ ?_ ?_
  · intro p hp c hc hd hmin hne
    by_cases e3 : c = 3
    · subst e3
      obtain rfl : p = 5 := S2 3 (by norm_num) (by norm_num) (small_notMem hN (by norm_num)) p hp 5 h5P hd (by norm_num)
      rw [b3, b5]; norm_num
    by_cases e5 : c = 5
    · subst e5
      have hge := child_5_ge_19 (hP p hp).1 (hP p hp).2 hd
      rw [b5]; exact step_ge (t := 19) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e7 : c = 7
    · subst e7; exact absurd hc h7not
    by_cases e31 : c = 31
    · subst e31
      rcases child_31_eq_61_or_ge_991 (hP p hp).1 (hP p hp).2 hd (hmin_all p 31 hmin (by norm_num)) with rfl | hge
      · rw [b31, b61]; norm_num
      · rw [b31]; exact step_ge (t := 991) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e61 : c = 61
    · subst e61
      have hge := child_61_ge_487 (hP p hp).1 (hP p hp).2 hd
      rw [b61]; exact step_ge (t := 487) (by norm_num) hge (hB p hp).2 (by norm_num)
    by_cases e127 : c = 127
    · subst e127
      have hge := R127 (hP p hp).1 hd (hmin_all p 127 hmin (by norm_num))
      rw [b127]; exact step_ge (t := 32257) (by norm_num) hge (hB p hp).2 (by norm_num)
    exact absurd (bd c e3 e5 e7 e31 e61 e127) hne
  · rw [b3, b7, b31, b127]; norm_num
  · rw [b3, b7, b31, b127]; norm_num

/-- When `{3, 5, 7, 13} ⊆ P`, every additional prime in `P` is at least `67`. -/
theorem extra_prime_ge_67 {m K K' : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK0 : 0 < K) (hKK : K ≤ K')
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (h3 : 3 ∈ P) (h5 : 5 ∈ P) (h7 : 7 ∈ P) (h13 : 13 ∈ P)
    {p : ℕ} (hpP : p ∈ P) (hnot : p ∉ ({3, 5, 7, 13} : Finset ℕ)) : 67 ≤ p := by
  have hsub : insert p ({3, 5, 7, 13} : Finset ℕ) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact hpP
    · exact h3
    · exact h5
    · exact h7
    · exact h13
  have hab := S_abund hP hK0 hKK E hsub
  rw [Finset.prod_insert hnot, Finset.prod_insert hnot] at hab
  have hL : ∏ x ∈ ({3, 5, 7, 13} : Finset ℕ), (x + 1) = 2688 := by decide
  have hR : ∏ x ∈ ({3, 5, 7, 13} : Finset ℕ), x = 1365 := by decide
  rw [hL, hR] at hab
  have hgt : 64 < p := by omega
  have hpp : p.Prime := (hP p hpP).1
  by_contra hlt
  have h65 : p = 65 ∨ p = 66 := by omega
  rcases h65 with rfl | rfl <;> norm_num at hpp

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2.H1 := by
  rintro ⟨A1, hA1⟩ ⟨A2, hA2⟩ ⟨A3, hA3⟩
  refine ⟨max 9 (max A1 (max A2 A3)), ?_⟩
  intro n h hS ha he
  by_cases hle : padicValNat 2 n ≤ 9
  · omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have hm : 10 ≤ n.factorization 2 := by omega
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn, hsim⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.simple_of_unique_repeated hn0 hS
  have hzpf : 257 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization 257 :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS 257).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({257} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {257}) h h2 hs'
  rw [filter_mem_singleton hzpf (by norm_num), Finset.prod_singleton, Finset.prod_singleton] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({257} : Finset ℕ))
  change (2 ^ n.factorization 2 + 1) * (1 + 257 ^ n.factorization 257) * ∏ p ∈ P, (p + 1) =
    2 ^ (n.factorization 2 + 1) * 257 ^ n.factorization 257 * ∏ p ∈ P, p at E
  have hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  have hP_sub : ∀ p ∈ P, p ∈ n.primeFactors := fun p hp =>
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hp).1
  have hK : ∀ c : ℕ, c.Prime → c ∣ 257 ^ n.factorization 257 → c ∈ ({257} : Finset ℕ) :=
    fun c hc hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hN : ∀ y ∈ ({257} : Finset ℕ), y.Prime ∧ 128 ≤ y ∧ ({257} : Finset ℕ).card + 3 ≤ y := by
    intro y hy; rw [Finset.mem_singleton] at hy; subst hy
    refine ⟨hz, by norm_num, ?_⟩; rw [Finset.card_singleton]; norm_num
  have hratio : ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) /
      ((257 ^ n.factorization 257 : ℕ) : ℚ) ≤ 1 + 1 / ((257 : ℕ) : ℚ) ^ 2 := by
    have hpow : (257 : ℚ) ^ 2 ≤ (257 : ℚ) ^ n.factorization 257 :=
      pow_le_pow_right₀ (by norm_num) hze
    have hinv : 1 / (257 : ℚ) ^ n.factorization 257 ≤ 1 / (257 : ℚ) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) hpow
    have hpos : (0 : ℚ) < (257 : ℚ) ^ n.factorization 257 := by positivity
    push_cast
    rw [add_div, div_self hpos.ne']
    linarith
  have hKK : 257 ^ n.factorization 257 ≤ 1 + 257 ^ n.factorization 257 ∧
      ∀ L : Finset ℕ, L ⊆ P →
        (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({257} : Finset ℕ)) ∧
          ¬ ∃ k, q + 1 = 2 ^ k) →
        ((1 + 257 ^ n.factorization 257 : ℕ) : ℚ) / ((257 ^ n.factorization 257 : ℕ) : ℚ) *
          ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 2101 / 2097 := by
    refine ⟨Nat.le_add_left _ _, fun L hLP hL => ?_⟩
    have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 257 ^ j := fun q hq =>
      zleaf_form hz (by norm_num) (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (zmass_257 L (fun q hq => ⟨hLp q hq, hform q hq⟩))
  have he64 : 64 ∣ n.factorization 257 := exp_div_64 hP E he
  obtain ⟨S1, -, S2, -, -, S4b, -, -⟩ := facts hP hK E
  -- Some prime p0 ∈ P must divide 3 into p0 + 1; otherwise case_top3L closes immediately.
  have hex3 : ∃ p0 ∈ P, 3 ∣ p0 + 1 := by
    by_contra hno
    push Not at hno
    exact case_top3L hP hN hK hKK E hm hno
  obtain ⟨p0, hp0P, hp03⟩ := hex3
  have h3P : 3 ∈ P := S1 3 (by norm_num) (by norm_num) (by decide) p0 hp0P hp03
  have h5P : 5 ∈ P := by
    by_cases hge : 23 ≤ p0
    · exact absurd (case_p0_ge_23 hP hN hK hKK E hm hp0P hp03 hge) id
    · have hp0p := (hP p0 hp0P).1
      have hp02 := (hP p0 hp0P).2
      have h9 : ¬ 3 * 3 ∣ p0 + 1 := S4b 3 (by norm_num) (by norm_num) (by decide) p0 hp0P
      have hlt : p0 < 23 := by omega
      have h2le := hp0p.two_le
      interval_cases p0
      all_goals first
        | omega
        | (norm_num at hp0p; done)
        | exact hp0P
        | exact absurd (case_p0_eq_11 hP hN hK hKK E hm hp0P) id
  have h7P : 7 ∈ P := by
    by_contra h7not
    exact case_seven_not_mem hP hN hK hKK E hm h5P h7not
  have hmod3 : ∀ p ∈ n.primeFactors, p ∈ ({2, 3, 5, 257} : Finset ℕ) ∨ p % 3 = 1 := by
    intro p hp
    by_cases h2p : p = 2; · exact Or.inl (by simp [h2p])
    by_cases h3p : p = 3; · exact Or.inl (by simp [h3p])
    by_cases h5p : p = 5; · exact Or.inl (by simp [h5p])
    by_cases h257p : p = 257; · exact Or.inl (by simp [h257p])
    right
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2p, hp⟩, by simp [h257p]⟩
    have hpp := (hP p hpP).1
    have h3nd : ¬ 3 ∣ p := fun hd => h3p ((hpp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd)
    have h3nd1 : ¬ 3 ∣ p + 1 := fun hd =>
      h5p (S2 3 (by norm_num) (by norm_num) (by decide) p hpP 5 h5P hd (by norm_num))
    have h1 : p % 3 ≠ 0 := fun h => h3nd (Nat.dvd_iff_mod_eq_zero.mpr h)
    have h2' : (p + 1) % 3 ≠ 0 := fun h => h3nd1 (Nat.dvd_iff_mod_eq_zero.mpr h)
    omega
  by_cases h13 : 13 ∣ n
  · have h13pf : 13 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h13, hn0⟩
    have h13P : 13 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨by norm_num, h13pf⟩, by decide⟩
    have hsub13 : ({3, 5, 7, 13} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact hP_sub 3 h3P
      · exact hP_sub 5 h5P
      · exact hP_sub 7 h7P
      · exact h13pf
    have hge67 : ∀ p ∈ n.primeFactors, p ∈ ({2, 3, 5, 7, 13, 257} : Finset ℕ) ∨ 67 ≤ p := by
      intro p hp
      by_cases hmem : p ∈ ({2, 3, 5, 7, 13, 257} : Finset ℕ)
      · exact Or.inl hmem
      · right
        have hp2 : p ≠ 2 := fun e => hmem (by simp [e])
        have hp257 : p ≠ 257 := fun e => hmem (by simp [e])
        have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hp2, hp⟩, by simp [hp257]⟩
        have hnot : p ∉ ({3, 5, 7, 13} : Finset ℕ) := fun h' => hmem (by
          simp only [Finset.mem_insert, Finset.mem_singleton] at h'
          rcases h' with rfl | rfl | rfl | rfl <;> decide)
        exact extra_prime_ge_67 hP (pow_pos hz.pos _) hKK.1 E h3P h5P h7P h13P hpP hnot
    have hA := hA1 n h hS ha he64 hsub13 hge67
    omega
  · by_cases h19 : 19 ∣ n
    · have h19pf : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, h19, hn0⟩
      have hsub19 : ({3, 5, 7, 19} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · exact hP_sub 3 h3P
        · exact hP_sub 5 h5P
        · exact hP_sub 7 h7P
        · exact h19pf
      have hA := hA3 n h hS ha he64 hsub19 h13 hmod3
      omega
    · have hsub7 : ({3, 5, 7} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hP_sub 3 h3P
        · exact hP_sub 5 h5P
        · exact hP_sub 7 h7P
      have hA := hA2 n h hS ha he64 hsub7 h13 h19 hmod3
      omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R1
