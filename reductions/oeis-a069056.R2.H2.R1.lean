import OMAReductions.R_oeis_a069056_R2
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.LucasPrimality

namespace OMA.R_oeis_a069056_R2_H2_R1

lemma closedAtDivisor {P : Finset ℕ} {a b : ℕ} (hab : a ∣ b)
    (h : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ b - 1 → r ∈ P) :
    ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ a - 1 → r ∈ P := by
  intro p hp r hr hd
  exact h p hp r hr (hd.trans (Nat.pow_sub_one_dvd_pow_sub_one p hab))

lemma exponentInClosedSet {P : Finset ℕ} {ell : ℕ} (hell : ell.Prime) (h2 : 2 ∈ P)
    (h : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ ell - 1 → r ∈ P) : ell ∈ P := by
  have hlt : 1 < 2 ^ ell := one_lt_pow₀ (by decide : 1 < (2 : ℕ)) hell.ne_zero
  have hbig : 1 < 2 ^ ell - 1 := by
    have hb : (2 : ℕ) ^ 2 ≤ 2 ^ ell := Nat.pow_le_pow_right (by decide) hell.two_le
    omega
  obtain ⟨r, hr, hdiv⟩ := Nat.exists_prime_and_dvd (ne_of_gt hbig)
  have hrP := h 2 h2 r hr hdiv
  let : Fact r.Prime := ⟨hr⟩
  have hmod : 1 ≡ (2 : ℕ) ^ ell [MOD r] := (Nat.modEq_iff_dvd' hlt.le).mpr hdiv
  have hpow : (2 : ZMod r) ^ ell = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod.symm
  have hnz : (2 : ZMod r) ≠ 0 := by
    intro hz
    simp [hz, hell.ne_zero] at hpow
  have hn1 : (2 : ZMod r) ≠ 1 := by
    intro he
    have hh : (1 : ZMod r) + 1 = 1 + 0 := by simpa [one_add_one_eq_two] using he
    exact one_ne_zero (add_left_cancel hh)
  have heq : orderOf (2 : ZMod r) = ell :=
    ((Nat.dvd_prime hell).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun hh => hn1 (orderOf_eq_one_iff.mp hh))
  have hrd : ell ∣ r - 1 := heq ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hnz)
  exact h r hrP ell hell (hrd.trans (Nat.sub_one_dvd_pow_sub_one r ell))

lemma mersenne89 : (2 ^ 89 - 1 : ℕ).Prime :=
  lucas_lehmer_sufficiency 89 (by decide) (by norm_num)

lemma smallestOddPrime {P : Finset ℕ} {e : ℕ} (he : e ∈ P) (he2 : e ≠ 2)
    (hprime : ∀ p ∈ P, p.Prime)
    (hclosed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ e - 1 → r ∈ P) :
    ∃ s ∈ P, 2 < s ∧ s ≤ e ∧ (∀ p ∈ P, p ≠ 2 → s ≤ p) ∧
      ∃ t : ℕ, s = 2 ^ t + 1 := by
  let Q := P.erase 2
  have heQ : e ∈ Q := Finset.mem_erase.mpr ⟨he2, he⟩
  have hn : Q.Nonempty := ⟨e, heQ⟩
  let s := Q.min' hn
  have hsQ : s ∈ Q := Finset.min'_mem Q hn
  have hsP := (Finset.mem_erase.mp hsQ).2
  have hsPrime := hprime s hsP
  have hs2 : 2 < s := lt_of_le_of_ne hsPrime.two_le (Finset.mem_erase.mp hsQ).1.symm
  have uniq {p : ℕ} (hp : p.Prime) (hd : p ∣ s - 1) : p = 2 := by
    by_contra hp2
    have hpP := hclosed s hsP p hp (hd.trans (Nat.sub_one_dvd_pow_sub_one s e))
    have hpQ : p ∈ Q := Finset.mem_erase.mpr ⟨hp2, hpP⟩
    have hsp := Finset.min'_le Q p hpQ
    have hps := Nat.le_of_dvd (show 0 < s - 1 by omega) hd
    omega
  have hsForm := Nat.eq_prime_pow_of_unique_prime_dvd (show s - 1 ≠ 0 by omega) @uniq
  refine ⟨s, hsP, hs2, Finset.min'_le Q e heQ, ?_, (s - 1).primeFactorsList.length, ?_⟩
  · intro p hp hp2
    exact Finset.min'_le Q p (Finset.mem_erase.mpr ⟨hp2, hp⟩)
  · omega

lemma boundedObstruction {P : Finset ℕ} {e : ℕ} (he : e.Prime) (hemod : e % 3 = 2)
    (hBound : e ≤ 250) (he2 : e ≠ 2) (heP : e ∈ P) (h2 : 2 ∈ P)
    (hmod : ∀ p ∈ P, p ≠ 2 → p % 3 = 2)
    (hclosed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ e - 1 → r ∈ P) : False := by
  have candidates : ∀ i : Fin 251, i.val.Prime → i.val % 3 = 2 → i.val ≠ 2 →
      i.val ∈ [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239] := by decide +kernel
  have hc := candidates ⟨e, by omega⟩ he hemod he2
  change e ∈ [5, 11, 17, 23, 29, 41, 47, 53, 59, 71, 83, 89, 101, 107, 113, 131, 137, 149, 167, 173, 179, 191, 197, 227, 233, 239] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  have forbid (r : ℕ) (hin : r ∈ P) (hne : r ≠ 2) (hbad : r % 3 ≠ 2) : False :=
    hbad (hmod r hin hne)
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid 31 (hclosed 2 h2 31 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 2 h2 89 (by norm_num) (by decide)
    exact forbid 67 (hclosed 89 h0 67 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 131071 (hclosed 2 h2 131071 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 2 h2 178481 (by norm_num) (by decide)
    exact forbid 97 (hclosed 178481 h0 97 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 2089 (hclosed 2 h2 2089 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 2 h2 13367 (by norm_num) (by decide)
    exact forbid 163 (hclosed 13367 h0 163 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 4513 (hclosed 2 h2 4513 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 6361 (hclosed 2 h2 6361 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 709 (hclosed 59 heP 709 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 7 (hclosed 71 heP 7 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 2 h2 167 (by norm_num) (by decide)
    exact forbid 499 (hclosed 167 h0 499 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 618970019642690137449562111 (hclosed 2 h2 618970019642690137449562111 mersenne89 (by decide)) (by decide) (by decide)
  · exact forbid 607 (hclosed 101 heP 607 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 107 heP 53 (by norm_num) (by decide)
    exact forbid 13 (hclosed 53 h0 13 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 3391 (hclosed 2 h2 3391 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 13 (hclosed 131 heP 13 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 124123 (hclosed 137 heP 124123 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 37 (hclosed 149 heP 37 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 16033 (hclosed 167 heP 16033 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 43 (hclosed 173 heP 43 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 2 h2 1433 (by norm_num) (by decide)
    have h1 := hclosed 1433 h0 233417 (by norm_num) (by decide)
    exact forbid 163 (hclosed 233417 h1 163 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 19 (hclosed 191 heP 19 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 7 (hclosed 197 heP 7 (by norm_num) (by decide)) (by decide) (by decide)
  · have h0 := hclosed 227 heP 113 (by norm_num) (by decide)
    exact forbid 7 (hclosed 113 h0 7 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 1399 (hclosed 2 h2 1399 (by norm_num) (by decide)) (by decide) (by decide)
  · exact forbid 5737 (hclosed 2 h2 5737 (by norm_num) (by decide)) (by decide) (by decide)

private lemma binaryPower {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    a ^ n = Nat.binaryRec 1 (fun b _ x => if b then x * x * a else x * x) n := by
  induction n using Nat.binaryRec with
  | zero => simp
  | bit b n ih =>
    rw [Nat.binaryRec_eq _ _ (Or.inl (by simp)), ← ih]
    cases b
    · simp [Nat.bit_false_apply, two_mul, pow_add]
    · simp [Nat.bit_true_apply, two_mul, pow_add]

private lemma prime_2017173451 : Nat.Prime 2017173451 := by
  apply lucas_primality 2017173451 (10 : ZMod 2017173451)
  · rw [binaryPower]
    decide +kernel
  · intro q hq hd
    rw [show (2017173451 : ℕ) - 1 = 2 * 3 * 5 * 5 * 199 * 67577 by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((((hd | hd) | hd) | hd) | hd) | hd
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 5)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 199)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 67577)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel

private lemma prime_24206081413 : Nat.Prime 24206081413 := by
  apply lucas_primality 24206081413 (5 : ZMod 24206081413)
  · rw [binaryPower]
    decide +kernel
  · intro q hq hd
    rw [show (24206081413 : ℕ) - 1 = 2 * 2 * 3 * 2017173451 by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq prime_2017173451).mp hd
      subst q
      rw [binaryPower]
      decide +kernel

private lemma prime_118755035412179 : Nat.Prime 118755035412179 := by
  apply lucas_primality 118755035412179 (2 : ZMod 118755035412179)
  · rw [binaryPower]
    decide +kernel
  · intro q hq hd
    rw [show (118755035412179 : ℕ) - 1 = 2 * 11 * 223 * 24206081413 by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with ((hd | hd) | hd) | hd
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 223)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq prime_24206081413).mp hd
      subst q
      rw [binaryPower]
      decide +kernel

private lemma prime_513668017883326358119 : Nat.Prime 513668017883326358119 := by
  apply lucas_primality 513668017883326358119 (17 : ZMod 513668017883326358119)
  · rw [binaryPower]
    decide +kernel
  · intro q hq hd
    rw [show (513668017883326358119 : ℕ) - 1 = 2 * 3 * 11 * 65537 * 118755035412179 by decide] at hd
    simp only [hq.dvd_mul] at hd
    rcases hd with (((hd | hd) | hd) | hd) | hd
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 2)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 3)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 11)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 65537)).mp hd
      subst q
      rw [binaryPower]
      decide +kernel
    · have hqEq := (Nat.prime_dvd_prime_iff_eq hq prime_118755035412179).mp hd
      subst q
      rw [binaryPower]
      decide +kernel

private lemma dvd_of_zmod_pow {r a e : ℕ} (ha : 1 ≤ a)
    (h : (a : ZMod r) ^ e = 1) : r ∣ a ^ e - 1 := by
  have hc : ((a ^ e : ℕ) : ZMod r) = (1 : ℕ) := by
    simpa only [Nat.cast_pow, Nat.cast_one] using h
  have hm := (ZMod.natCast_eq_natCast_iff _ _ _).mp hc.symm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ ha)).mp hm

private lemma largeFactor : 513668017883326358119 ∣ 2 ^ 65537 - 1 := by
  apply dvd_of_zmod_pow (by decide)
  change (2 : ZMod 513668017883326358119) ^ 65537 = 1
  rw [binaryPower]
  decide +kernel

private lemma lowPowerPlusOne {j : ℕ} (h1 : 250 < 2 ^ j + 1)
    (h2 : 2 ^ j + 1 ≤ 65537) (hp : (2 ^ j + 1 : ℕ).Prime) : j = 8 ∨ j = 16 := by
  have hj : j < 17 := by
    by_contra! he
    have hpow : 2 ^ 17 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) he
    omega
  have hj' : 8 ≤ j := by
    by_contra! he
    have hpow : 2 ^ j ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have cert : ∀ i : Fin 17, 8 < i.val → i.val < 16 →
      ∃ d : Fin 18, 2 ≤ d.val ∧ d.val ∣ 2 ^ i.val + 1 := by
    decide +kernel
  rcases eq_or_lt_of_le hj' with rfl | hj'
  · exact Or.inl rfl
  · right
    by_contra hne
    have hj'' : j < 16 := by omega
    obtain ⟨d, hd, hdiv⟩ := cert ⟨j, hj⟩ hj' hj''
    have hpw : 2 ^ 9 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj'
    have hdl : d.val < 18 := d.isLt
    rcases (Nat.dvd_prime hp).mp hdiv with h | h <;> omega

private lemma fermatObstruction {P : Finset ℕ} {e j : ℕ} (he : e = 2 ^ j + 1)
    (h1 : 250 < e) (h2 : e ≤ 65537) (hp : e.Prime) (heP : e ∈ P) (hTwo : 2 ∈ P)
    (hMod : ∀ p ∈ P, p ≠ 2 → p % 3 = 2)
    (hClosed : ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ e - 1 → r ∈ P) : False := by
  have badFactor (n a r : ℕ) (hn : e = n) (ha : a ∈ P) (hr : r.Prime)
      (hd : r ∣ a ^ n - 1) (hr2 : r ≠ 2) (hr3 : r % 3 ≠ 2) : False :=
    hr3 (hMod r (hClosed a ha r hr (hn ▸ hd)) hr2)
  rcases lowPowerPlusOne (he ▸ h1) (he ▸ h2) (he ▸ hp) with rfl | rfl
  · have he' : e = 257 := by simpa using he
    have hd : 21589 ∣ 257 ^ 257 - 1 := by
      apply dvd_of_zmod_pow (by decide)
      change (257 : ZMod 21589) ^ 257 = 1
      rw [binaryPower]
      decide +kernel
    exact badFactor 257 257 21589 he' (he' ▸ heP) (by norm_num) hd (by decide) (by decide)
  · have he' : e = 65537 := by simpa using he
    exact badFactor 65537 2 513668017883326358119 he' hTwo
      prime_513668017883326358119 largeFactor (by decide) (by decide)

/-- The prime exponent is the smallest odd prime of the putative closed set.
Consequently one less than the exponent is a power of two. -/
def H1 : Prop := ∀ e j : ℕ, 65537 < e → e.Prime → e % 3 = 2 → e = 2 ^ j + 1 →
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → e ∈ P →
    (∀ p ∈ P, p ≠ 2 → p % 3 = 2 ∧ e ≤ p) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ e - 1 → r ∈ P

/-- A smaller odd prime must occur, and its predecessor is a power of two. -/
def H2 : Prop := ∀ e : ℕ, 250 < e → e.Prime → e % 3 = 2 →
  ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) → 2 ∈ P → e ∈ P →
    (∀ p ∈ P, p ≠ 2 → p % 3 = 2) →
    (∃ s ∈ P, 2 < s ∧ s < e ∧ ∃ j : ℕ, s = 2 ^ j + 1) →
    ¬ ∀ p ∈ P, ∀ r : ℕ, r.Prime → r ∣ p ^ e - 1 → r ∈ P

theorem main : H1 → H2 → OMA.R_oeis_a069056_R2.H2 := by
  intro h1 h2 c hc hcOdd _ P hP hTwo _ hMod hClosed
  obtain ⟨e, he, hed⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  have he2 : e ≠ 2 := by
    intro heq
    subst e
    exact (Nat.not_even_iff_odd.mpr hcOdd) (even_iff_two_dvd.mpr hed)
  have hClosed' := closedAtDivisor hed hClosed
  have heP := exponentInClosedSet he hTwo hClosed'
  have heMod := hMod e heP he2
  by_cases hBound : e ≤ 250
  · exact boundedObstruction he heMod hBound he2 heP hTwo hMod hClosed'
  have heLarge : 250 < e := by omega
  obtain ⟨s, hsP, hs2, hse, hLeast, j, hsPow⟩ :=
    smallestOddPrime heP he2 hP hClosed'
  rcases lt_or_eq_of_le hse with hslt | rfl
  · exact h2 e heLarge he heMod P hP hTwo heP hMod ⟨s, hsP, hs2, hslt, j, hsPow⟩ hClosed'
  · by_cases hLimit : s ≤ 65537
    · exact fermatObstruction hsPow heLarge hLimit he heP hTwo hMod hClosed'
    · exact h1 s j (by omega) he heMod hsPow P hP hTwo heP
        (fun p hp hp2 => ⟨hMod p hp hp2, hLeast p hp hp2⟩) hClosed'

end OMA.R_oeis_a069056_R2_H2_R1
