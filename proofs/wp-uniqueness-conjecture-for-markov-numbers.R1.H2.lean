import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

namespace MarkovTwicePrimePower

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)

theorem size_bounds {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c) (hc : 6 ≤ c) :
    a < c ∧ b < c ∧ 6 * a ^ 2 ≤ c := by
  have hcop := (OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime h).1
  have hbc := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_lt_of_gt_two (by omega) h
  obtain ⟨ha, hab, _, heq⟩ := h
  have hsq := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_sq_add_lt ha hab hbc heq
  have hab' : a < b := by
    rcases lt_or_eq_of_le hab with h1 | h1
    · exact h1
    · exfalso
      subst h1
      have : a = 1 := by simpa using hcop
      subst this
      have : c ^ 2 + 2 = 3 * c := by omega
      nlinarith
  refine ⟨by omega, hbc, ?_⟩
  have key : (6 : ℤ) * (a : ℤ) ^ 2 ≤ c := by
    have E : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by exact_mod_cast heq
    have A1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
    have AB : (a : ℤ) < b := by exact_mod_cast hab'
    have BC : (b : ℤ) < c := by exact_mod_cast hbc
    have SQ : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 < (c : ℤ) ^ 2 := by exact_mod_cast hsq
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = 3 * a * b - c := ⟨_, rfl⟩
    have cd : (c : ℤ) * d = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
      rw [hd]; linear_combination -E
    have dpos : 0 < d := by
      by_contra hn
      have : (c : ℤ) * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (by omega)
      nlinarith only [this, cd, A1, AB]
    have D1 : (1 : ℤ) ≤ d := by omega
    have db : d ≤ b := by
      by_contra hn
      have h1 : 0 < ((c : ℤ) - b) * (d - b) := mul_pos (by omega) (by omega)
      have h2 : ((c : ℤ) - b) * (d - b) = (a : ℤ) ^ 2 + 2 * (b : ℤ) ^ 2 - 3 * a * (b : ℤ) ^ 2 := by
        have : (c : ℤ) = 3 * a * b - d := by omega
        linear_combination cd - (b : ℤ) * this
      have h3 : (a : ℤ) ^ 2 ≤ (b : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) AB.le 2
      have h4 : (b : ℤ) ^ 2 * 1 ≤ (b : ℤ) ^ 2 * a := mul_le_mul_of_nonneg_left A1 (sq_nonneg _)
      have h5 : (a : ℤ) * (b : ℤ) ^ 2 = (b : ℤ) ^ 2 * a := by ring
      have h6 : 3 * (a : ℤ) * (b : ℤ) ^ 2 = 3 * ((b : ℤ) ^ 2 * a) := by ring
      omega
    have E2 : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + d ^ 2 = 3 * a * b * d := by
      have : (c : ℤ) = 3 * a * b - d := by omega
      linear_combination -cd + d * this
    have dlt : d < b := by
      rcases lt_or_eq_of_le db with h1 | h1
      · exact h1
      · exfalso
        rw [h1] at E2
        have h4 : (b : ℤ) ^ 2 * 1 ≤ (b : ℤ) ^ 2 * a := mul_le_mul_of_nonneg_left A1 (sq_nonneg _)
        have h5 : 3 * (a : ℤ) * b * b = 3 * ((b : ℤ) ^ 2 * a) := by ring
        have h6 : 0 < (a : ℤ) ^ 2 := by positivity
        have h7 : (a : ℤ) ^ 2 < (b : ℤ) ^ 2 := pow_lt_pow_left₀ AB (by omega) two_ne_zero
        omega
    have big : ∃ M : ℤ, (a : ℤ) ≤ M ∧ d ≤ M ∧ M < b ∧ M ≤ a * d ∧
        M ^ 2 - 3 * a * d * M + a ^ 2 + d ^ 2 ≤ 0 := by
      rcases le_total (a : ℤ) d with h1 | h1
      · refine ⟨d, h1, le_rfl, dlt, le_mul_of_one_le_left (by omega) A1, ?_⟩
        have h2 : (a : ℤ) ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ (by omega) h1 2
        have h4 : d ^ 2 * 1 ≤ d ^ 2 * a := mul_le_mul_of_nonneg_left A1 (sq_nonneg _)
        have h5 : 3 * (a : ℤ) * d * d = 3 * (d ^ 2 * a) := by ring
        have h7 : 0 ≤ d ^ 2 := sq_nonneg _
        omega
      · refine ⟨a, le_rfl, h1, AB, le_mul_of_one_le_right (by omega) D1, ?_⟩
        have h2 : d ^ 2 ≤ (a : ℤ) ^ 2 := pow_le_pow_left₀ (by omega) h1 2
        have h4 : (a : ℤ) ^ 2 * 1 ≤ (a : ℤ) ^ 2 * d := mul_le_mul_of_nonneg_left D1 (sq_nonneg _)
        have h5 : 3 * (a : ℤ) * d * a = 3 * ((a : ℤ) ^ 2 * d) := by ring
        have h7 : 0 ≤ (a : ℤ) ^ 2 := sq_nonneg _
        omega
    have two : 2 * (a : ℤ) ≤ b := by
      obtain ⟨M, hMa, hMd, hMb, hMp, hf⟩ := big
      have other : 3 * (a : ℤ) * d - b ≤ M := by
        by_contra hn
        have h1 : 0 < ((b : ℤ) - M) * (3 * a * d - b - M) := mul_pos (by omega) (by omega)
        have h2 : ((b : ℤ) - M) * (3 * a * d - b - M) = M ^ 2 - 3 * a * d * M + a ^ 2 + d ^ 2 := by
          linear_combination -E2
        omega
      have h5 : 3 * (a : ℤ) * d = 3 * (a * d) := by ring
      have h6 : (a : ℤ) ≤ a * d := le_mul_of_one_le_right (by omega) D1
      omega
    rcases eq_or_lt_of_le A1 with a1 | a2
    · have : (6 : ℤ) ≤ c := by exact_mod_cast hc
      rw [← a1]; omega
    have cab : (c : ℤ) = 3 * a * b - d := by omega
    rcases eq_or_lt_of_le D1 with d1 | d2
    · rw [← d1] at E2 cab
      have five : 5 * (a : ℤ) ≤ 2 * b := by
        by_contra hn
        have h1 : ((b : ℤ) - 2 * a) * (2 * b - 5 * a) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
        have h2 : ((b : ℤ) - 2 * a) * (2 * b - 5 * a) = 8 * (a : ℤ) ^ 2 - 3 * (a * b) - 2 := by
          linear_combination 2 * E2
        have h3 : (a : ℤ) * (2 * b) ≤ a * (5 * a - 1) :=
          mul_le_mul_of_nonneg_left (by omega) (by omega)
        have h4 : (a : ℤ) * (2 * b) = 2 * (a * b) := by ring
        have h5 : (a : ℤ) * (5 * a - 1) = 5 * a ^ 2 - a := by ring
        have h6 : 2 * (a : ℤ) ≤ a ^ 2 := by
          rw [sq]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have h1 : (a : ℤ) * (5 * a) ≤ a * (2 * b) := mul_le_mul_of_nonneg_left five (by omega)
      have h2 : (a : ℤ) * (2 * b) = 2 * (a * b) := by ring
      have h3 : (a : ℤ) * (5 * a) = 5 * a ^ 2 := by ring
      have h4 : 3 * (a : ℤ) * b = 3 * (a * b) := by ring
      have h6 : 2 * (a : ℤ) ≤ a ^ 2 := by
        rw [sq]; exact mul_le_mul_of_nonneg_right (by omega) (by omega)
      omega
    · have four : 4 * (a : ℤ) ≤ b := by
        obtain ⟨M, hMa, hMd, hMb, hMp, hf⟩ := big
        have h5 : 3 * (a : ℤ) * d - b ≤ M := by
          by_contra hn
          have h1 : 0 < ((b : ℤ) - M) * (3 * a * d - b - M) := mul_pos (by omega) (by omega)
          have h2 : ((b : ℤ) - M) * (3 * a * d - b - M) = M ^ 2 - 3 * a * d * M + a ^ 2 + d ^ 2 := by
            linear_combination -E2
          omega
        have h6 : 3 * (a : ℤ) * d = 3 * (a * d) := by ring
        have h7 : (a : ℤ) * 2 ≤ a * d := mul_le_mul_of_nonneg_left (by omega) (by omega)
        omega
      have h1 : (b : ℤ) ≤ a * b := le_mul_of_one_le_left (by omega) A1
      have h2 : 3 * (a : ℤ) * b = 3 * (a * b) := by ring
      have h3 : (a : ℤ) * (4 * a) ≤ a * b := mul_le_mul_of_nonneg_left four (by omega)
      have h4 : (a : ℤ) * (4 * a) = 4 * a ^ 2 := by ring
      omega
  exact_mod_cast key

theorem dvd_sq {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (a b a' b' c : ℤ) (hc : c = 2 * (p : ℤ) ^ k)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    (h' : a' ^ 2 + b' ^ 2 + c ^ 2 = 3 * a' * b' * c)
    (ha : ¬ (p : ℤ) ∣ a) (ha' : ¬ (p : ℤ) ∣ a')
    (hd : (p : ℤ) ^ k ∣ a * b' - a' * b) : ((p : ℤ) ^ k) ^ 2 ∣ a * b' - a' * b := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ hk.ne'
  have hpc : (p : ℤ) ∣ c := hc ▸ dvd_mul_of_dvd_right hpm _
  have hsum : (p : ℤ) ∣ a ^ 2 + b ^ 2 := by
    have : a ^ 2 + b ^ 2 = c * (3 * a * b - c) := by linear_combination h
    rw [this]; exact dvd_mul_of_dvd_left hpc _
  have hn : ¬ (p : ℤ) ∣ a * a' - b * b' := by
    intro hh
    have h1 : (p : ℤ) ∣ a' * (a ^ 2 - b ^ 2) := by
      have : a' * (a ^ 2 - b ^ 2) = a * (a * a' - b * b') + b * (a * b' - a' * b) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hh _) (dvd_mul_of_dvd_right (hpm.trans hd) _)
    have h2 : (p : ℤ) ∣ a ^ 2 - b ^ 2 := (hpZ.dvd_or_dvd h1).resolve_left ha'
    have h3 : (p : ℤ) ∣ 2 * a ^ 2 := by
      have : 2 * a ^ 2 = (a ^ 2 + b ^ 2) + (a ^ 2 - b ^ 2) := by ring
      rw [this]; exact dvd_add hsum h2
    rcases hpZ.dvd_or_dvd h3 with h4 | h4
    · have : p ∣ 2 := by exact_mod_cast h4
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    · exact ha (hpZ.dvd_of_dvd_pow h4)
  have id : (a * b' - a' * b) * (a * a' - b * b') = c ^ 2 * (a * b - a' * b') := by
    linear_combination (a' * b') * h - (a * b) * h'
  have : ((p : ℤ) ^ k) ^ 2 ∣ (a * b' - a' * b) * (a * a' - b * b') := by
    rw [id, hc]
    exact ⟨4 * (a * b - a' * b'), by ring⟩
  have hcop : IsCoprime (((p : ℤ) ^ k) ^ 2) (a * a' - b * b') := by
    rw [← pow_mul]
    exact ((Prime.coprime_iff_not_dvd hpZ).mpr hn).pow_left
  exact hcop.dvd_of_dvd_mul_right this

end MarkovTwicePrimePower

theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H2 := by
  intro a b c a' b' ht ht' heven h4mod hcard
  obtain ⟨m, hm⟩ := heven
  have hc2m : c = 2 * m := by omega
  have modd : m % 2 = 1 := by omega
  have hc0 : c ≠ 0 := by
    intro h
    rw [h] at h4mod
    exact h4mod rfl
  obtain ⟨p, hS⟩ := Finset.card_eq_one.mp hcard
  have hpm : p ∈ c.primeFactors.erase 2 := by rw [hS]; exact Finset.mem_singleton_self p
  obtain ⟨hp2, hpf⟩ := Finset.mem_erase.mp hpm
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors hpf
  have hm0 : m ≠ 0 := by omega
  have allp : ∀ q : ℕ, q.Prime → q ∣ m → q = p := by
    intro q hq hqm
    have hq2 : q ≠ 2 := by
      intro h
      rw [h] at hqm
      omega
    have : q ∈ c.primeFactors.erase 2 :=
      Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hc2m ▸ dvd_mul_of_dvd_right hqm _, hc0⟩⟩
    rw [hS] at this
    exact Finset.mem_singleton.mp this
  have hmk : m = p ^ m.primeFactorsList.length :=
    Nat.eq_prime_pow_of_unique_prime_dvd hm0 fun hq hqm => allp _ hq hqm
  obtain ⟨k, hmk⟩ : ∃ k, m = p ^ k := ⟨_, hmk⟩
  have hpm' : p ∣ m := by
    have : p ∣ 2 * m := hc2m ▸ hpc
    rcases hp.dvd_mul.mp this with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h) hp2
    · exact h
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero] at hmk
      rw [hmk] at hpm'
      exact absurd hpm' hp.not_dvd_one
    · exact h
  have m3 : 3 ≤ m := by
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hpm'
    have := hp.two_le
    omega
  have hc6 : 6 ≤ c := by omega
  have cop := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht
  have cop' := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht'
  obtain ⟨hac, hbc, h6⟩ := MarkovTwicePrimePower.size_bounds ht hc6
  obtain ⟨hac', hbc', h6'⟩ := MarkovTwicePrimePower.size_bounds ht' hc6
  have nd : ∀ x : ℕ, x.Coprime c → ¬ (p : ℤ) ∣ (x : ℤ) ∧ x % 2 = 1 := by
    intro x hx
    constructor
    · intro h
      have h1 : p ∣ x := by exact_mod_cast h
      have h2 : p ∣ 1 := hx.gcd_eq_one ▸ Nat.dvd_gcd h1 hpc
      exact hp.not_dvd_one h2
    · by_contra h
      have h1 : 2 ∣ x := by omega
      have h2 : 2 ∣ 1 := hx.gcd_eq_one ▸ Nat.dvd_gcd h1 ⟨m, hc2m⟩
      omega
  have na := nd a cop.2.2
  have na' := nd a' cop'.2.2
  have nb := nd b cop.2.1
  have nb' := nd b' cop'.2.1
  obtain ⟨ha0, hab, _, heq⟩ := ht
  obtain ⟨ha0', hab', _, heq'⟩ := ht'
  have E : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by exact_mod_cast heq
  have E' : (a' : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a' * b' * c := by exact_mod_cast heq'
  have hC : (c : ℤ) = 2 * (p : ℤ) ^ k := by exact_mod_cast hmk ▸ hc2m
  have hM : (m : ℤ) = (p : ℤ) ^ k := by exact_mod_cast hmk
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have A0 : (0 : ℤ) < a := by exact_mod_cast ha0
  have A0' : (0 : ℤ) < a' := by exact_mod_cast ha0'
  have B0 : (0 : ℤ) < b := by exact_mod_cast (lt_of_lt_of_le ha0 hab)
  have B0' : (0 : ℤ) < b' := by exact_mod_cast (lt_of_lt_of_le ha0' hab')
  have BC : (b : ℤ) < c := by exact_mod_cast hbc
  have BC' : (b' : ℤ) < c := by exact_mod_cast hbc'
  have C6 : (6 : ℤ) ≤ c := by exact_mod_cast hc6
  have S : 6 * (a : ℤ) ^ 2 ≤ c := by exact_mod_cast h6
  have S' : 6 * (a' : ℤ) ^ 2 ≤ c := by exact_mod_cast h6'
  have prod : (p : ℤ) ^ k ∣ ((a : ℤ) * b' - a' * b) * ((a : ℤ) * b' + a' * b) := by
    refine ⟨2 * ((a : ℤ) ^ 2 * (3 * a' * b' - c) - (a' : ℤ) ^ 2 * (3 * a * b - c)), ?_⟩
    have : ((a : ℤ) * b' - a' * b) * ((a : ℤ) * b' + a' * b)
        = (c : ℤ) * ((a : ℤ) ^ 2 * (3 * a' * b' - c) - (a' : ℤ) ^ 2 * (3 * a * b - c)) := by
      linear_combination (a : ℤ) ^ 2 * E' - (a' : ℤ) ^ 2 * E
    rw [this, hC]; ring
  have split : (p : ℤ) ^ k ∣ (a : ℤ) * b' - a' * b ∨ (p : ℤ) ^ k ∣ (a : ℤ) * b' + a' * b := by
    by_cases h1 : (p : ℤ) ∣ (a : ℤ) * b' - a' * b
    · have h2 : ¬ (p : ℤ) ∣ (a : ℤ) * b' + a' * b := by
        intro h2
        have h3 : (p : ℤ) ∣ 2 * ((a : ℤ) * b') := by
          have : 2 * ((a : ℤ) * b') = ((a : ℤ) * b' - a' * b) + ((a : ℤ) * b' + a' * b) := by ring
          rw [this]; exact dvd_add h1 h2
        rcases hpZ.dvd_or_dvd h3 with h4 | h4
        · have : p ∣ 2 := by exact_mod_cast h4
          exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
        · rcases hpZ.dvd_or_dvd h4 with h5 | h5
          · exact na.1 h5
          · exact nb'.1 h5
      have hcop : IsCoprime ((p : ℤ) ^ k) ((a : ℤ) * b' + a' * b) :=
        ((Prime.coprime_iff_not_dvd hpZ).mpr h2).pow_left
      exact Or.inl (hcop.dvd_of_dvd_mul_right prod)
    · have hcop : IsCoprime ((p : ℤ) ^ k) ((a : ℤ) * b' - a' * b) :=
        ((Prime.coprime_iff_not_dvd hpZ).mpr h1).pow_left
      exact Or.inr (hcop.dvd_of_dvd_mul_left prod)
  have two : ∀ x : ℤ, (2 : ℤ) ∣ x → ((p : ℤ) ^ k) ^ 2 ∣ x → 2 * ((p : ℤ) ^ k) ^ 2 ∣ x := by
    intro x h1 h2
    have : IsCoprime (2 : ℤ) (((p : ℤ) ^ k) ^ 2) := by
      rw [← hM]
      have h3 : IsCoprime (2 : ℤ) (m : ℤ) := ⟨-((m / 2 : ℕ) : ℤ), 1, by omega⟩
      exact h3.pow_right
    exact this.mul_dvd h1 h2
  have half : 2 * (2 * ((p : ℤ) ^ k) ^ 2) = (c : ℤ) ^ 2 := by rw [hC]; ring
  have par : (2 : ℤ) ∣ (a : ℤ) * b' - a' * b := by
    have h1 : a * b' % 2 = 1 := by rw [Nat.mul_mod, na.2, nb'.2]
    have h2 : a' * b % 2 = 1 := by rw [Nat.mul_mod, na'.2, nb.2]
    have h3 : (2 : ℤ) ∣ ((a * b' : ℕ) : ℤ) - ((a' * b : ℕ) : ℤ) := by omega
    exact_mod_cast h3
  have c2 : 0 < (c : ℤ) ^ 2 := pow_pos (by omega) 2
  have p1 : 0 < (a : ℤ) * b' := mul_pos A0 B0'
  have p2 : 0 < (a' : ℤ) * b := mul_pos A0' B0
  rcases split with h | h
  · have h2 := two _ par (MarkovTwicePrimePower.dvd_sq hp hp2 hk a b a' b' c hC E E' na.1 na'.1 h)
    have h0 : (a : ℤ) * b' - a' * b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      have s : ∀ x y : ℤ, 0 < x → 6 * x ^ 2 ≤ c → 0 < y → y < c → 6 * (x * y) < (c : ℤ) ^ 2 := by
        intro x y x0 hx y0 hy
        have h1 : x ≤ x ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_left x0.le (by omega)
        have h2 : 6 * x * y ≤ (c : ℤ) * y := mul_le_mul_of_nonneg_right (by omega) y0.le
        have h3 : (c : ℤ) * y < c * c := mul_lt_mul_of_pos_left hy (by omega)
        have h4 : 6 * x * y = 6 * (x * y) := by ring
        have h5 : (c : ℤ) * c = c ^ 2 := by ring
        omega
      have u := s a b' A0 S B0' BC'
      have v := s a' b A0' S' B0 BC
      rw [abs_lt]
      constructor <;> omega
    have hn : a * b' = a' * b := by
      have : (a : ℤ) * b' = a' * b := by omega
      exact_mod_cast this
    have d1 : a ∣ a' := cop.1.dvd_of_dvd_mul_right ⟨b', hn.symm⟩
    have d2 : a' ∣ a := cop'.1.dvd_of_dvd_mul_right ⟨b, hn⟩
    have haa : a = a' := Nat.dvd_antisymm d1 d2
    refine ⟨haa, ?_⟩
    rw [← haa] at hn
    exact (Nat.eq_of_mul_eq_mul_left ha0 hn).symm
  · exfalso
    have E2 : (a' : ℤ) ^ 2 + (3 * a' * c - b') ^ 2 + (c : ℤ) ^ 2 = 3 * a' * (3 * a' * c - b') * c := by
      linear_combination E'
    have e : (a : ℤ) * (3 * a' * c - b') - a' * b = 3 * (a * a' * c) - a * b' - a' * b := by ring
    have hd : (p : ℤ) ^ k ∣ (a : ℤ) * (3 * a' * c - b') - a' * b := by
      have : (a : ℤ) * (3 * a' * c - b') - a' * b = c * (3 * a * a') - ((a : ℤ) * b' + a' * b) := by ring
      rw [this]
      exact dvd_sub (dvd_mul_of_dvd_left (hC ▸ dvd_mul_left _ _) _) h
    have par2 : (2 : ℤ) ∣ (a : ℤ) * (3 * a' * c - b') - a' * b := by
      have : (a : ℤ) * (3 * a' * c - b') - a' * b
          = 2 * (3 * a * a' * (p : ℤ) ^ k - a * b') + ((a : ℤ) * b' - a' * b) := by rw [hC]; ring
      rw [this]; exact dvd_add (dvd_mul_right _ _) par
    have h2 := two _ par2 (MarkovTwicePrimePower.dvd_sq hp hp2 hk a b a' (3 * a' * c - b') c hC E E2 na.1 na'.1 hd)
    have s : 6 * ((a : ℤ) * a') ≤ c := by
      rcases le_total (a : ℤ) a' with h1 | h1
      · have : (a : ℤ) * a' ≤ a' ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right h1 A0'.le
        omega
      · have : (a : ℤ) * a' ≤ a ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_left h1 A0.le
        omega
    have u : (a : ℤ) * b' < a * a' * c := by
      have : (b' : ℤ) < a' * c := lt_of_lt_of_le BC' (le_mul_of_one_le_left (by omega) (by omega))
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left this A0
    have v : (a' : ℤ) * b < a * a' * c := by
      have : (b : ℤ) < a * c := lt_of_lt_of_le BC (le_mul_of_one_le_left (by omega) (by omega))
      have := mul_lt_mul_of_pos_left this A0'
      have e : (a' : ℤ) * (a * c) = a * a' * c := by ring
      omega
    have t : 6 * ((a : ℤ) * a' * c) ≤ (c : ℤ) ^ 2 := by
      have := mul_le_mul_of_nonneg_right s (show (0 : ℤ) ≤ c by omega)
      have e1 : 6 * ((a : ℤ) * a') * c = 6 * (a * a' * c) := by ring
      have e2 : (c : ℤ) * c = c ^ 2 := by ring
      omega
    have w : 0 < (a : ℤ) * a' * c := mul_pos (mul_pos A0 A0') (by omega)
    have h0 : (a : ℤ) * (3 * a' * c - b') - a' * b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [e, abs_lt]
      constructor <;> omega
    omega
