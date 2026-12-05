import OMAStatements.S_mo_413105

namespace D7Powers

lemma power_form {n p : ℕ} (hn : 1 < n) (hf : n.primeFactors = {p}) :
    ∃ k : ℕ, 0 < k ∧ n = p^k := by
  have heq := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
  rw [hf, Finset.prod_singleton] at heq
  refine ⟨n.factorization p, ?_, heq⟩
  by_contra h
  have hh : n.factorization p = 0 := by omega
  rw [hh, pow_zero] at heq
  omega

lemma base_le_pow {a : ℕ} (ha : 0 < a) : 3 ≤ 3^a := by
  simpa using pow_le_pow_right' (a := (3 : ℕ)) (by omega) (show 1 ≤ a by omega)

lemma three_mod_eight (b : ℕ) : 3^b % 8 = 1 ∨ 3^b % 8 = 3 := by
  induction b with
  | zero => norm_num
  | succ b ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h <;> rw [h] <;> norm_num

lemma three_mod_one {b : ℕ} (hb : 3^b % 8 = 1) : ∃ c, b = 2*c := by
  have hq : 3^(2*(b/2)) % 8 = 1 := by
    rw [pow_mul, Nat.pow_mod]
    norm_num
  have hr : 3^b % 8 = 3^(b%2) % 8 := by
    calc
      _ = (3^(b%2) * 3^(2*(b/2))) % 8 := by
        rw [← pow_add]
        exact congrArg (fun e : ℕ => 3^e % 8) (by omega)
      _ = _ := by rw [Nat.mul_mod, hq, mul_one, Nat.mod_mod]
  have hm : b % 2 = 0 := by
    rcases Nat.mod_two_eq_zero_or_one b with hm | hm
    · exact hm
    · rw [hm] at hr
      norm_num at hr
      omega
  exact ⟨b/2, by omega⟩

lemma two_power_neighbors {m a : ℕ} (hm : 3 ≤ m)
    (h : (m-1)*(m+1) = 2^a) : m = 3 := by
  have hl : m-1 ∣ 2^a := ⟨m+1, h.symm⟩
  have hr : m+1 ∣ 2^a := ⟨m-1, by simpa [mul_comm] using h.symm⟩
  obtain ⟨u, _, hu⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hl
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hr
  have huv : u ≤ v := (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp (by
    rw [← hu, ← hv]
    omega)
  have hd : m-1 ∣ m+1 := by rw [hu, hv]; exact pow_dvd_pow 2 huv
  have hd2 : m-1 ∣ 2 := by
    have hh := Nat.dvd_sub hd (dvd_refl (m-1))
    convert hh using 1 <;> omega
  have := Nat.le_of_dvd (by omega : 0 < 2) hd2
  omega

lemma two_three {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 2^a+1 = 3^b) :
    2^a = 2 ∨ 2^a = 8 := by
  have hd3 : 3 ∣ 2^a+1 := by rw [h]; exact dvd_pow_self 3 hb.ne'
  by_cases hlarge : 3 ≤ a
  · have hd8 : 8 ∣ 2^a := by change 2^3 ∣ 2^a; exact pow_dvd_pow 2 hlarge
    have hmod : 3^b % 8 = 1 := by
      rw [← h, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd8]
    obtain ⟨c, hbc⟩ := three_mod_one hmod
    have hc : 0 < c := by omega
    let m : ℕ := 3^c
    have hm : 3 ≤ m := base_le_pow hc
    have hs : m^2 = 2^a+1 := by
      change (3^c)^2 = 2^a+1
      rw [← pow_mul]
      have he : c*2 = b := by omega
      rw [he]
      exact h.symm
    have hp : (m-1)*(m+1) = 2^a := by
      have hpred : m-1+1 = m := by omega
      nlinarith
    have he := two_power_neighbors hm hp
    rw [he] at hs
    right
    omega
  · interval_cases a
    · exact Or.inl rfl
    · norm_num at hd3

lemma three_two {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : 3^a+1 = 2^b) :
    3^a = 3 := by
  have hmin := base_le_pow ha
  by_cases hlarge : 3 ≤ b
  · have hd8 : 8 ∣ 2^b := by change 2^3 ∣ 2^b; exact pow_dvd_pow 2 hlarge
    have he : (3^a+1) % 8 = 0 := by rw [h]; exact Nat.mod_eq_zero_of_dvd hd8
    rw [Nat.add_mod] at he
    rcases three_mod_eight a with hm | hm <;> rw [hm] at he <;> norm_num at he
  · interval_cases b <;> norm_num at h ⊢ <;> omega

theorem whole : type_of% @OMA.S_mo_413105.main := by
  have pf2 : (2 : ℕ).primeFactors = {2} := by
    exact Nat.primeFactors_prime_pow (k := 1) (by decide) Nat.prime_two
  have pf3 : (3 : ℕ).primeFactors = {3} := by
    exact Nat.primeFactors_prime_pow (p := 3) (k := 1) (by decide) (by decide)
  have pf4 : (4 : ℕ).primeFactors = {2} := by
    exact Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two
  have pf8 : (8 : ℕ).primeFactors = {2} := by
    exact Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two
  have pf9 : (9 : ℕ).primeFactors = {3} := by
    exact Nat.primeFactors_prime_pow (p := 3) (k := 2) (by decide) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · ext n
    simp only [Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, h2, h3⟩
      obtain ⟨a, ha, han⟩ := power_form hn h2
      obtain ⟨b, hb, hbn⟩ := power_form (by omega : 1 < n+1) h3
      have h : 2^a+1 = 3^b := by omega
      rcases two_three ha hb h with he | he
      · left; omega
      · right; omega
    · rintro (rfl | rfl)
      · exact ⟨by decide, pf2, pf3⟩
      · exact ⟨by decide, pf8, pf9⟩
  · ext n
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hn, h3, h2⟩
      obtain ⟨a, ha, han⟩ := power_form hn h3
      obtain ⟨b, hb, hbn⟩ := power_form (by omega : 1 < n+1) h2
      have h : 3^a+1 = 2^b := by omega
      have he := three_two ha hb h
      omega
    · rintro rfl
      exact ⟨by decide, pf3, pf4⟩
  · intro n hn
    have hp (m : ℕ) (hm : m ≠ 0) : 2 ∈ m.primeFactors ↔ 2 ∣ m := by
      simp [Nat.mem_primeFactors, hm, Nat.prime_two]
    rw [hp n (by omega), hp (n+1) (by omega)]
    omega

end D7Powers

theorem OMA.solution : type_of% @OMA.S_mo_413105.main := D7Powers.whole
