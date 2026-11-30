import OMAReductions.R_Erdos1052_erdos_1052_R41

namespace A9E1052R41

lemma le42 (x : ℕ) : x ^ 2 ≤ x ^ 4 := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp
  · exact Nat.pow_le_pow_right h (by norm_num)

lemma fact6 (x : ℕ) : 1 + x ^ 6 = (1 + x ^ 2) * (x ^ 4 - x ^ 2 + 1) := by
  have h := le42 x
  zify [h]
  ring

lemma mod3 (x : ℕ) : (x ^ 4 - x ^ 2 + 1) % 3 = 1 := by
  have h := le42 x
  have hm : x ^ 4 % 3 = x ^ 2 % 3 := by
    rw [Nat.pow_mod, Nat.pow_mod x 2]
    have : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    rcases this with h' | h' | h' <;> simp [h']
  omega

lemma mod2 (x : ℕ) : (x ^ 4 - x ^ 2 + 1) % 2 = 1 := by
  have h := le42 x
  have hm : x ^ 4 % 2 = x ^ 2 % 2 := by
    rw [Nat.pow_mod, Nat.pow_mod x 2]
    have : x % 2 = 0 ∨ x % 2 = 1 := by omega
    rcases this with h' | h' <;> simp [h']
  omega

lemma coprime (x : ℕ) : Nat.Coprime (1 + x ^ 2) (x ^ 4 - x ^ 2 + 1) := by
  have h := le42 x
  apply Nat.coprime_of_dvd
  intro k hk h1 h2
  have h3 : (k : ℤ) ∣ 3 := by
    have e : (3 : ℤ) = ((x ^ 4 - x ^ 2 + 1 : ℕ) : ℤ) - ((1 + x ^ 2 : ℕ) : ℤ) * ((x : ℤ) ^ 2 - 2) := by
      push_cast [Nat.cast_sub h]
      ring
    rw [e]
    exact dvd_sub (Int.natCast_dvd_natCast.mpr h2)
      (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr h1) _)
  have h3' : k ∣ 3 := by exact_mod_cast h3
  have hk3 : k = 3 := (Nat.prime_dvd_prime_iff_eq hk Nat.prime_three).mp h3'
  subst hk3
  have := mod3 x
  omega

lemma mod12 (x r : ℕ) (hr : r.Prime) (hd : r ∣ x ^ 4 - x ^ 2 + 1) : r % 12 = 1 := by
  haveI := Fact.mk hr
  have h := le42 x
  have hr2 : r ≠ 2 := by
    rintro rfl
    have := mod2 x
    omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have := mod3 x
    omega
  have h0 : (x : ZMod r) ^ 4 - (x : ZMod r) ^ 2 + 1 = 0 := by
    have := (ZMod.natCast_eq_zero_iff _ r).mpr hd
    push_cast [Nat.cast_sub h] at this
    exact this
  generalize (x : ZMod r) = a at h0
  have h6 : a ^ 6 = -1 := by linear_combination (a ^ 2 + 1) * h0
  have h12 : a ^ 12 = 1 := by linear_combination (a ^ 6 - 1) * h6
  have two_ne : (2 : ZMod r) ≠ 0 := by
    intro h2
    have : ((2 : ℕ) : ZMod r) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp this)
  have three_ne : (3 : ZMod r) ≠ 0 := by
    intro h2
    have : ((3 : ℕ) : ZMod r) = 0 := by exact_mod_cast h2
    rw [ZMod.natCast_eq_zero_iff] at this
    exact hr3 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp this)
  have ha0 : a ≠ 0 := by
    intro h'
    rw [h'] at h0
    norm_num at h0
  have hn6 : ¬ orderOf a ∣ 6 := by
    intro hd6
    have h1 := orderOf_dvd_iff_pow_eq_one.mp hd6
    rw [h6] at h1
    apply two_ne
    linear_combination -h1
  have hn4 : ¬ orderOf a ∣ 4 := by
    intro hd4
    have h4 := orderOf_dvd_iff_pow_eq_one.mp hd4
    apply three_ne
    have e2 : a ^ 2 = 2 := by linear_combination h4 - h0
    linear_combination h4 - (a ^ 2 + 2) * e2
  have hdvd12 : orderOf a ∣ 12 := orderOf_dvd_of_pow_eq_one h12
  have hd := ZMod.orderOf_dvd_card_sub_one ha0
  have hr1 := hr.two_le
  generalize orderOf a = o at hn6 hn4 hdvd12 hd
  have hle : o ≤ 12 := Nat.le_of_dvd (by norm_num) hdvd12
  interval_cases o <;> omega

lemma r1_exists (x : ℕ) (hx : 2 ≤ x) :
    ∃ r, r.Prime ∧ r ∣ x ^ 4 - x ^ 2 + 1 ∧ r % 12 = 1 := by
  have h := le42 x
  have hbig : 2 ≤ x ^ 4 - x ^ 2 + 1 := by
    have h4 : 4 ≤ x ^ 2 := by nlinarith
    have e : x ^ 4 = x ^ 2 * x ^ 2 := by ring
    have : x ^ 2 + 2 ≤ x ^ 4 := by rw [e]; nlinarith
    omega
  have hp : (x ^ 4 - x ^ 2 + 1).minFac.Prime := Nat.minFac_prime (by omega)
  exact ⟨_, hp, Nat.minFac_dvd _, mod12 x _ hp (Nat.minFac_dvd _)⟩

lemma r2_exists (x : ℕ) (hx : 2 ≤ x) : ∃ r, r.Prime ∧ r ∣ 1 + x ^ 2 ∧ r % 4 = 1 := by
  obtain ⟨m, hm, hmodd, hm1⟩ : ∃ m, m ∣ 1 + x ^ 2 ∧ m % 2 = 1 ∧ 2 ≤ m := by
    rcases Nat.even_or_odd' x with ⟨k, hk | hk⟩
    · have e : x ^ 2 = 4 * k ^ 2 := by subst hk; ring
      refine ⟨1 + x ^ 2, dvd_rfl, by omega, ?_⟩
      nlinarith
    · have e : 1 + x ^ 2 = (2 * k ^ 2 + 2 * k + 1) * 2 := by subst hk; ring
      refine ⟨2 * k ^ 2 + 2 * k + 1, ⟨2, e⟩, by omega, by omega⟩
  have hr : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hrm : m.minFac ∣ m := Nat.minFac_dvd m
  have hr2 : m.minFac % 2 = 1 := by
    rcases hr.eq_two_or_odd with h | h
    · exfalso
      rw [h] at hrm
      omega
    · exact h
  refine ⟨m.minFac, hr, hrm.trans hm, ?_⟩
  haveI := Fact.mk hr
  have hx2 : (x : ZMod m.minFac) ^ 2 = -1 := by
    have := (ZMod.natCast_eq_zero_iff _ m.minFac).mpr (hrm.trans hm)
    push_cast at this
    linear_combination this
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one hx2
  omega

lemma distinct (x r₁ r₂ : ℕ) (hr1 : r₁.Prime) (h1 : r₁ ∣ x ^ 4 - x ^ 2 + 1)
    (h2 : r₂ ∣ 1 + x ^ 2) : r₁ ≠ r₂ := by
  rintro rfl
  have hg := Nat.dvd_gcd h2 h1
  rw [(coprime x).gcd_eq_one] at hg
  exact hr1.one_lt.ne' (Nat.dvd_one.mp hg)

lemma partB (n : ℕ) (hn : 0 < n)
    (hprod : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n)
    (p : ℕ) (hp : p ∈ n.primeFactors) (h6 : 6 ∣ n.factorization p) :
    ∃ r₁ ∈ n.primeFactors, ∃ r₂ ∈ n.primeFactors,
        r₁ ≠ r₂ ∧ r₁ % 12 = 1 ∧ 13 ≤ r₁ ∧ r₂ % 4 = 1 ∧
        r₁ * r₂ ∣ 1 + p ^ n.factorization p := by
  have hpp := Nat.prime_of_mem_primeFactors hp
  have he : 1 ≤ n.factorization p :=
    (hpp.dvd_iff_one_le_factorization hn.ne').mp (Nat.dvd_of_mem_primeFactors hp)
  obtain ⟨t, ht⟩ := h6
  have ht1 : t ≠ 0 := by rintro rfl; omega
  have hy : 2 ≤ p ^ t := le_trans hpp.two_le (Nat.le_self_pow ht1 p)
  have hpe : p ^ n.factorization p = (p ^ t) ^ 6 := by
    rw [ht, ← pow_mul, mul_comm]
  obtain ⟨r₁, hr1, hr1d, hr1m⟩ := r1_exists (p ^ t) hy
  obtain ⟨r₂, hr2, hr2d, hr2m⟩ := r2_exists (p ^ t) hy
  have hdiv : r₁ * r₂ ∣ 1 + p ^ n.factorization p := by
    rw [hpe, fact6 (p ^ t), mul_comm (1 + (p ^ t) ^ 2)]
    exact mul_dvd_mul hr1d hr2d
  have hdvd2n : 1 + p ^ n.factorization p ∣ 2 * n :=
    hprod ▸ Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hp
  have hmem : ∀ r, r.Prime → r % 2 = 1 → r ∣ 1 + p ^ n.factorization p →
      r ∈ n.primeFactors := by
    intro r hr hodd hd
    have h2n := hd.trans hdvd2n
    have hcop : Nat.Coprime r 2 := (Nat.coprime_primes hr Nat.prime_two).mpr (by omega)
    exact Nat.mem_primeFactors.mpr ⟨hr, hcop.dvd_of_dvd_mul_left h2n, hn.ne'⟩
  have hne := distinct (p ^ t) r₁ r₂ hr1 hr1d hr2d
  have h2 := hr1.two_le
  refine ⟨r₁, hmem r₁ hr1 (by omega) ((dvd_mul_right r₁ r₂).trans hdiv),
    r₂, hmem r₂ hr2 (by omega) ((dvd_mul_left r₂ r₁).trans hdiv),
    hne, hr1m, by omega, hr2m, hdiv⟩

end A9E1052R41

open A9E1052R41 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R41.H1 := by
  refine ⟨fun x _ => ⟨fact6 x, mod3 x, coprime x, fun r hr hd => mod12 x r hr hd, fun hx2 => ?_⟩,
    fun n hn hprod p hp h6 => partB n hn hprod p hp h6⟩
  obtain ⟨r₁, hr1, hr1d, hr1m⟩ := r1_exists x hx2
  obtain ⟨r₂, hr2, hr2d, hr2m⟩ := r2_exists x hx2
  exact ⟨r₁, r₂, hr1, hr2, distinct x r₁ r₂ hr1 hr1d hr2d, hr1d, hr2d, hr1m, hr2m⟩
