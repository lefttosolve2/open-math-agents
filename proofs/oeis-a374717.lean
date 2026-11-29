import OMAStatements.S_oeis_a374717
import Mathlib

/-!
Proof that A374717 is a permutation of A318400.

Write F(n) = G(n-1, 0) where G(x, z) reads the binary digits of x from the least significant
one: a 1 with t zeros to its right (counting from offset z) contributes the prime P(z+t).
This is De Vlieger's closed form. Then:
* G(·, z) is injective and its values are exactly the positive numbers whose prime factors
  are all P(i) with i ≥ z; hence F is a bijection from n ≥ 1 onto A318400.
* For n = 2^j: F(n) = 2^j = a(n).
* For n = 2^j + k with 1 ≤ k < 2^j, writing w = k - 1, F(n) = P(Z) * F(k) where Z is the number
  of zeros among the j low binary digits of w; and for every i < Z, P(i) * F(k) = F(n') for
  some n' < n (insert a 1 into the binary digits of w just right of a zero). So by induction
  the greedy choice "least novel P(i) * a(k)" is exactly P(Z) * a(k), i.e. a(n) = F(n).
-/

namespace OMA.A374717Proof

open OMA.S_oeis_a374717

lemma P_strictMono : StrictMono P := by
  intro i j h
  unfold P
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) h
  have := Nat.one_le_two_pow (n := i)
  omega

lemma P_prime (i : ℕ) : (P i).Prime := Nat.prime_nth_prime _

lemma P_zero : P 0 = 2 := by simp [P, Nat.nth_prime_zero_eq_two]

lemma P_pos (i : ℕ) : 0 < P i := (P_prime i).pos

/-- Binary reading: G(x, z). -/
noncomputable def G (x z : ℕ) : ℕ :=
  if x = 0 then 1 else if x % 2 = 1 then P z * G (x / 2) z else G (x / 2) (z + 1)
termination_by x
decreasing_by all_goals omega

lemma G_zero (z : ℕ) : G 0 z = 1 := by rw [G]; simp

lemma G_odd (y z : ℕ) : G (2 * y + 1) z = P z * G y z := by
  rw [G]; simp only [if_neg (by omega : 2 * y + 1 ≠ 0), if_pos (by omega : (2 * y + 1) % 2 = 1)]
  congr 2; omega

lemma G_even (y z : ℕ) : G (2 * y) z = G y (z + 1) := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp [G_zero]
  rw [G]; simp only [if_neg (by omega : 2 * y ≠ 0), if_neg (by omega : ¬ (2 * y) % 2 = 1)]
  congr 1; omega

/-- Number of zeros among the j low binary digits of w. -/
def Z : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j + 1, w => (if w % 2 = 0 then 1 else 0) + Z j (w / 2)

lemma G_pos (x z : ℕ) : 0 < G x z := by
  induction x using Nat.strong_induction_on generalizing z with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp [G_zero]
      rw [G_even]; exact ih y (by omega) _
    · rw [G_odd]; exact Nat.mul_pos (P_pos z) (ih y (by omega) z)

lemma G_ge_two (x z : ℕ) (hx : 0 < x) : 2 ≤ G x z := by
  induction x using Nat.strong_induction_on generalizing z with
  | _ x ih =>
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rw [G_even]; exact ih y (by omega) _ (by omega)
    · rw [G_odd]
      have := (P_prime z).two_le
      have := G_pos y z
      nlinarith

lemma not_dvd (z : ℕ) : ∀ x w, z < w → ¬ P z ∣ G x w := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro w hw
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp only [mul_zero, G_zero, Nat.dvd_one]
        exact (P_prime z).one_lt.ne'
      rw [G_even]; exact ih y (by omega) _ (by omega)
    · rw [G_odd]
      intro h
      rcases (Nat.Prime.dvd_mul (P_prime z)).1 h with h1 | h1
      · have := (Nat.prime_dvd_prime_iff_eq (P_prime z) (P_prime w)).1 h1
        have := P_strictMono.injective this
        omega
      · exact ih y (by omega) w hw h1

lemma G_inj : ∀ x y z, G x z = G y z → x = y := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y z h
    rcases Nat.eq_zero_or_pos x with rfl | hx
    · rcases Nat.eq_zero_or_pos y with rfl | hy
      · rfl
      · have := G_ge_two y z hy; rw [G_zero] at h; omega
    rcases Nat.eq_zero_or_pos y with rfl | hy
    · have := G_ge_two x z hx; rw [G_zero] at h; omega
    rcases Nat.even_or_odd' x with ⟨x', rfl | rfl⟩ <;>
      rcases Nat.even_or_odd' y with ⟨y', rfl | rfl⟩
    · rw [G_even, G_even] at h
      have := ih x' (by omega) y' (z + 1) h
      omega
    · rw [G_even, G_odd] at h
      exact absurd (h ▸ dvd_mul_right _ _) (not_dvd z x' (z + 1) (by omega))
    · rw [G_odd, G_even] at h
      exact absurd (h ▸ dvd_mul_right _ _) (not_dvd z y' (z + 1) (by omega))
    · rw [G_odd, G_odd] at h
      have h2 := Nat.eq_of_mul_eq_mul_left (P_pos z) h
      have := ih x' (by omega) y' z h2
      omega

lemma G_factors : ∀ x z p, p.Prime → p ∣ G x z → ∃ i, z ≤ i ∧ p = P i := by
  intro x
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro z p hp hd
    rcases Nat.even_or_odd' x with ⟨y, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos y with rfl | hy
      · simp only [mul_zero, G_zero, Nat.dvd_one] at hd
        exact absurd hd hp.one_lt.ne'
      rw [G_even] at hd
      obtain ⟨i, hi, rfl⟩ := ih y (by omega) (z + 1) p hp hd
      exact ⟨i, by omega, rfl⟩
    · rw [G_odd] at hd
      rcases (Nat.Prime.dvd_mul hp).1 hd with h1 | h1
      · exact ⟨z, le_rfl, (Nat.prime_dvd_prime_iff_eq hp (P_prime z)).1 h1⟩
      · exact ih y (by omega) z p hp h1

lemma G_pow (j z : ℕ) : G (2 ^ j - 1) z = P z ^ j := by
  induction j with
  | zero => simp [G_zero]
  | succ j ih =>
    have h1 : 2 ^ (j + 1) - 1 = 2 * (2 ^ j - 1) + 1 := by
      have := Nat.one_le_two_pow (n := j); rw [pow_succ]; omega
    rw [h1, G_odd, ih, pow_succ]; ring

lemma G_top : ∀ j w z, w < 2 ^ j → G (2 ^ j + w) z = P (z + Z j w) * G w z := by
  intro j
  induction j with
  | zero =>
    intro w z hw
    have : w = 0 := by simpa using hw
    subst this
    simpa [Z, G_zero] using G_odd 0 z
  | succ j ih =>
    intro w z hw
    rcases Nat.even_or_odd' w with ⟨y, rfl | rfl⟩
    · have hy : y < 2 ^ j := by rw [pow_succ] at hw; omega
      have e : 2 ^ (j + 1) + 2 * y = 2 * (2 ^ j + y) := by rw [pow_succ]; ring
      rw [e, G_even, ih y (z + 1) hy, G_even]
      simp only [Z, show 2 * y % 2 = 0 by omega, if_true, show 2 * y / 2 = y by omega]
      congr 2; omega
    · have hy : y < 2 ^ j := by rw [pow_succ] at hw; omega
      have e : 2 ^ (j + 1) + (2 * y + 1) = 2 * (2 ^ j + y) + 1 := by rw [pow_succ]; ring
      rw [e, G_odd, ih y z hy, G_odd]
      simp only [Z, show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega]
      simp only [one_ne_zero, if_false, zero_add]
      ring

lemma G_ins : ∀ j w z i, w < 2 ^ j → z ≤ i → i < z + Z j w →
    ∃ w', w' < 2 ^ j + w ∧ G w' z = P i * G w z := by
  intro j
  induction j with
  | zero => intro w z i _ h1 h2; simp [Z] at h2; omega
  | succ j ih =>
    intro w z i hw h1 h2
    rcases Nat.even_or_odd' w with ⟨y, rfl | rfl⟩
    · have hy : y < 2 ^ j := by rw [pow_succ] at hw; omega
      simp only [Z, show 2 * y % 2 = 0 by omega, if_true, show 2 * y / 2 = y by omega] at h2
      rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
      · refine ⟨2 * (2 * y) + 1, ?_, G_odd _ _⟩
        rw [pow_succ]; omega
      · obtain ⟨w'', hw'', he⟩ := ih y (z + 1) i hy (by omega) (by omega)
        refine ⟨2 * w'', ?_, ?_⟩
        · rw [pow_succ]; omega
        · rw [G_even, G_even, he]
    · have hy : y < 2 ^ j := by rw [pow_succ] at hw; omega
      simp only [Z, show (2 * y + 1) % 2 = 1 by omega, show (2 * y + 1) / 2 = y by omega,
        one_ne_zero, if_false, zero_add] at h2
      obtain ⟨w'', hw'', he⟩ := ih y z i hy h1 h2
      refine ⟨2 * w'' + 1, ?_, ?_⟩
      · rw [pow_succ]; omega
      · rw [G_odd, G_odd, he]; ring

/-- Every positive number with all prime factors among P(i), i ≥ z, is a value of G(·, z). -/
lemma G_surj : ∀ v z, 0 < v → (∀ p ∈ v.primeFactors, ∃ i, z ≤ i ∧ p = P i) →
    ∃ x, G x z = v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ihv =>
    -- inner induction on how far z is below v
    suffices H : ∀ N z, v ≤ z + N → 0 < v → (∀ p ∈ v.primeFactors, ∃ i, z ≤ i ∧ p = P i) →
        ∃ x, G x z = v by
      intro z hv hf; exact H v z (by omega) hv hf
    intro N
    induction N with
    | zero =>
      intro z hvz hv hf
      rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.2 hv.ne') with h1 | h1
      · exact ⟨0, by rw [G_zero]; exact h1⟩
      · exfalso
        obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show v ≠ 1 by omega)
        obtain ⟨i, hi, rfl⟩ := hf p (Nat.mem_primeFactors.2 ⟨hp, hpd, hv.ne'⟩)
        have h3 := Nat.le_of_dvd hv hpd
        have h4 := Nat.add_two_le_nth_prime (2 ^ i - 1)
        have h5 : i < 2 ^ i := Nat.lt_two_pow_self
        unfold P at h3
        omega
    | succ N ihN =>
      intro z hvz hv hf
      by_cases hd : P z ∣ v
      · obtain ⟨u, rfl⟩ := hd
        have hu : 0 < u := Nat.pos_of_mul_pos_left hv
        have hlt : u < P z * u := by
          have := (P_prime z).one_lt; nlinarith
        obtain ⟨x, hx⟩ := ihv u hlt z hu (fun p hp =>
          hf p (Nat.primeFactors_mono (dvd_mul_left u (P z)) hv.ne' hp))
        exact ⟨2 * x + 1, by rw [G_odd, hx]⟩
      · obtain ⟨x, hx⟩ := ihN (z + 1) (by omega) hv (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := hf p hp
          refine ⟨i, ?_, rfl⟩
          rcases Nat.eq_or_lt_of_le hi with rfl | h
          · exact absurd (Nat.dvd_of_mem_primeFactors hp) hd
          · omega)
        exact ⟨2 * x, by rw [G_even, hx]⟩

/-! ## The list of values -/

lemma vals_length (n : ℕ) : (vals n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [vals, ih]

lemma a_succ (n : ℕ) : a (n + 1) = next (n + 1) (vals n) := by
  simp [a, vals, List.getD_eq_getElem?_getD, vals_length]

lemma vals_getD (n : ℕ) : ∀ i, i < n → (vals n).getD i 0 = a (i + 1) := by
  induction n with
  | zero => intro i h; omega
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_ge i n with h | h
    · rw [vals, List.getD_append _ _ _ _ (by rw [vals_length]; exact h), ih i h]
    · have : i = n := by omega
      subst this
      rfl

lemma mem_vals (n v : ℕ) : v ∈ vals n ↔ ∃ j, 1 ≤ j ∧ j ≤ n ∧ a j = v := by
  induction n with
  | zero => simp [vals]
  | succ n ih =>
    rw [vals, List.mem_append, ih, List.mem_singleton, ← a_succ]
    constructor
    · rintro (⟨j, h1, h2, h3⟩ | h)
      · exact ⟨j, h1, by omega, h3⟩
      · exact ⟨n + 1, by omega, le_rfl, h.symm⟩
    · rintro ⟨j, h1, h2, h3⟩
      rcases Nat.lt_or_ge j (n + 1) with h | h
      · exact Or.inl ⟨j, h1, by omega, h3⟩
      · right; have : j = n + 1 := by omega
        subst this; exact h3.symm

/-! ## The closed form -/

lemma key : ∀ n, 1 ≤ n → a n = G (n - 1) 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [a_succ, next]
    set j := Nat.log 2 (m + 1) with hj
    have hle : 2 ^ j ≤ m + 1 := Nat.pow_log_le_self 2 (by omega)
    have hlt : m + 1 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    split_ifs with hpow
    · rw [show m + 1 - 1 = 2 ^ j - 1 by omega, G_pow, P_zero]
      exact hpow
    · set k := m + 1 - 2 ^ j with hk
      have hk1 : 1 ≤ k := by omega
      have hkj : k < 2 ^ j := by rw [pow_succ] at hlt; omega
      have hk2 : k - 1 < m := by have := Nat.one_le_two_pow (n := j); omega
      rw [vals_getD m (k - 1) hk2, show k - 1 + 1 = k by omega, ih k (by omega) hk1]
      set w := k - 1 with hw
      have hwj : w < 2 ^ j := by omega
      have hn1 : m + 1 - 1 = 2 ^ j + w := by omega
      rw [hn1, G_top j w 0 hwj, zero_add]
      have hmem : P (Z j w) * G w 0 ∈
          {v : ℕ | (∃ i, v = P i * G w 0) ∧ v ∉ vals m} := by
        refine ⟨⟨_, rfl⟩, ?_⟩
        rw [mem_vals]
        rintro ⟨i, hi1, hi2, hi3⟩
        rw [ih i (by omega) hi1, ← zero_add (Z j w), ← G_top j w 0 hwj] at hi3
        have := G_inj _ _ _ hi3
        omega
      apply le_antisymm (Nat.sInf_le hmem)
      apply le_csInf ⟨_, hmem⟩
      rintro u ⟨⟨i, rfl⟩, hu⟩
      by_cases hi : i < Z j w
      · exfalso
        obtain ⟨w', hw', he⟩ := G_ins j w 0 i hwj (Nat.zero_le _) (by omega)
        apply hu
        rw [mem_vals]
        refine ⟨w' + 1, by omega, by omega, ?_⟩
        rw [ih (w' + 1) (by omega) (by omega), Nat.add_sub_cancel, he]
      · exact Nat.mul_le_mul_right _ (P_strictMono.monotone (by omega))

end OMA.A374717Proof

open OMA.S_oeis_a374717 OMA.A374717Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a374717.main := by
  refine ⟨fun n m hn hm h => ?_, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rw [key n hn, key m hm] at h
    have := G_inj _ _ _ h
    omega
  · obtain ⟨x, hx⟩ := G_surj v 0 hv.1 (fun p hp => by
      obtain ⟨i, rfl⟩ := hv.2 p hp
      exact ⟨i, Nat.zero_le _, rfl⟩)
    exact ⟨x + 1, by omega, by rw [key (x + 1) (by omega), Nat.add_sub_cancel, hx]⟩
  · rintro ⟨n, hn, rfl⟩
    rw [key n hn]
    refine ⟨G_pos _ _, fun p hp => ?_⟩
    obtain ⟨i, -, h⟩ := G_factors _ _ p (Nat.prime_of_mem_primeFactors hp)
      (Nat.dvd_of_mem_primeFactors hp)
    exact ⟨i, h⟩
