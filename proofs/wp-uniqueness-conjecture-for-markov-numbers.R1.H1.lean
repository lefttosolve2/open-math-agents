import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

namespace MarkovPrimePower

open OMA.S_wp_uniqueness_conjecture_for_markov_numbers (IsNormalizedMarkovTriple)

theorem size_bounds {a b c : ℕ} (h : IsNormalizedMarkovTriple a b c) (hc : 2 < c) :
    a < c ∧ b < c ∧ 4 * a ^ 2 ≤ c := by
  have hcop := (OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime h).1
  have hbc := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_lt_of_gt_two hc h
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
  have key : (4 : ℤ) * (a : ℤ) ^ 2 ≤ c := by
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
    have two : 2 * (a : ℤ) ≤ b := by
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
      obtain ⟨M, hMa, hMd, hMb, hMp, hf⟩ : ∃ M : ℤ, (a : ℤ) ≤ M ∧ d ≤ M ∧ M < b ∧ M ≤ a * d ∧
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
      have other : 3 * (a : ℤ) * d - b ≤ M := by
        by_contra hn
        have h1 : 0 < ((b : ℤ) - M) * (3 * a * d - b - M) := mul_pos (by omega) (by omega)
        have h2 : ((b : ℤ) - M) * (3 * a * d - b - M) = M ^ 2 - 3 * a * d * M + a ^ 2 + d ^ 2 := by
          linear_combination -E2
        omega
      have h5 : 3 * (a : ℤ) * d = 3 * (a * d) := by ring
      have h6 : (a : ℤ) ≤ a * d := le_mul_of_one_le_right (by omega) D1
      omega
    have cab : 2 * (a : ℤ) * b ≤ c := by
      have h1 : (b : ℤ) ≤ a * b := le_mul_of_one_le_left (by omega) A1
      have h2 : 3 * (a : ℤ) * b = 3 * (a * b) := by ring
      have h3 : 2 * (a : ℤ) * b = 2 * (a * b) := by ring
      omega
    have h1 : 2 * (a : ℤ) * (2 * a) ≤ 2 * a * b := mul_le_mul_of_nonneg_left two (by omega)
    have h2 : 2 * (a : ℤ) * (2 * a) = 4 * a ^ 2 := by ring
    omega
  exact_mod_cast key

theorem dvd_sq {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : 0 < k)
    (a b a' b' c : ℤ) (hc : c = (p : ℤ) ^ k)
    (h : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c)
    (h' : a' ^ 2 + b' ^ 2 + c ^ 2 = 3 * a' * b' * c)
    (ha : ¬ (p : ℤ) ∣ a) (ha' : ¬ (p : ℤ) ∣ a')
    (hd : c ∣ a * b' - a' * b) : c ^ 2 ∣ a * b' - a' * b := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpc : (p : ℤ) ∣ c := hc ▸ dvd_pow_self _ hk.ne'
  have hsum : (p : ℤ) ∣ a ^ 2 + b ^ 2 := by
    have : a ^ 2 + b ^ 2 = c * (3 * a * b - c) := by linear_combination h
    rw [this]; exact dvd_mul_of_dvd_left hpc _
  have hn : ¬ (p : ℤ) ∣ a * a' - b * b' := by
    intro hh
    have h1 : (p : ℤ) ∣ a' * (a ^ 2 - b ^ 2) := by
      have : a' * (a ^ 2 - b ^ 2) = a * (a * a' - b * b') + b * (a * b' - a' * b) := by ring
      rw [this]
      exact dvd_add (dvd_mul_of_dvd_right hh _) (dvd_mul_of_dvd_right (hpc.trans hd) _)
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
  have : c ^ 2 ∣ (a * b' - a' * b) * (a * a' - b * b') := ⟨_, id⟩
  have hcop : IsCoprime (c ^ 2) (a * a' - b * b') := by
    rw [hc, ← pow_mul]
    exact ((Prime.coprime_iff_not_dvd hpZ).mpr hn).pow_left
  exact hcop.dvd_of_dvd_mul_right this

end MarkovPrimePower

theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H1 := by
  intro a b c a' b' ht ht' hodd hcard
  have hc2 : 2 < c := by
    rcases hodd with ⟨m, hm⟩
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0] at hm
      simp [hm] at hcard
    · omega
  obtain ⟨p, k, hp, hk, hpk⟩ : ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ p ^ k = c := by
    have : IsPrimePow c := isPrimePow_iff_card_primeFactors_eq_one.mpr hcard
    exact (isPrimePow_nat_iff c).mp this
  have hpc : p ∣ c := hpk ▸ dvd_pow_self p hk.ne'
  have hp2 : p ≠ 2 := by
    intro h
    rw [h] at hpc
    rcases hodd with ⟨m, hm⟩
    omega
  have cop := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht
  have cop' := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht'
  obtain ⟨hac, hbc, h4⟩ := MarkovPrimePower.size_bounds ht hc2
  obtain ⟨hac', hbc', h4'⟩ := MarkovPrimePower.size_bounds ht' hc2
  have nd : ∀ x : ℕ, x.Coprime c → ¬ (p : ℤ) ∣ (x : ℤ) := by
    intro x hx h
    have h1 : p ∣ x := by exact_mod_cast h
    have h2 : p ∣ 1 := hx.gcd_eq_one ▸ Nat.dvd_gcd h1 hpc
    exact hp.not_dvd_one h2
  have na := nd a cop.2.2
  have na' := nd a' cop'.2.2
  have nb' := nd b' cop'.2.1
  obtain ⟨ha0, hab, _, heq⟩ := ht
  obtain ⟨ha0', hab', _, heq'⟩ := ht'
  have E : (a : ℤ) ^ 2 + (b : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a * b * c := by exact_mod_cast heq
  have E' : (a' : ℤ) ^ 2 + (b' : ℤ) ^ 2 + (c : ℤ) ^ 2 = 3 * a' * b' * c := by exact_mod_cast heq'
  have hC : (c : ℤ) = (p : ℤ) ^ k := by exact_mod_cast hpk.symm
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpcZ : (p : ℤ) ∣ (c : ℤ) := by exact_mod_cast hpc
  have A0 : (0 : ℤ) < a := by exact_mod_cast ha0
  have A0' : (0 : ℤ) < a' := by exact_mod_cast ha0'
  have B0 : (0 : ℤ) < b := by exact_mod_cast (lt_of_lt_of_le ha0 hab)
  have B0' : (0 : ℤ) < b' := by exact_mod_cast (lt_of_lt_of_le ha0' hab')
  have AC : (a : ℤ) < c := by exact_mod_cast hac
  have AC' : (a' : ℤ) < c := by exact_mod_cast hac'
  have BC : (b : ℤ) < c := by exact_mod_cast hbc
  have BC' : (b' : ℤ) < c := by exact_mod_cast hbc'
  have prod : (c : ℤ) ∣ ((a : ℤ) * b' - a' * b) * ((a : ℤ) * b' + a' * b) := by
    refine ⟨(a : ℤ) ^ 2 * (3 * a' * b' - c) - (a' : ℤ) ^ 2 * (3 * a * b - c), ?_⟩
    linear_combination (a : ℤ) ^ 2 * E' - (a' : ℤ) ^ 2 * E
  have split : (c : ℤ) ∣ (a : ℤ) * b' - a' * b ∨ (c : ℤ) ∣ (a : ℤ) * b' + a' * b := by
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
          · exact na h5
          · exact nb' h5
      have hcop : IsCoprime (c : ℤ) ((a : ℤ) * b' + a' * b) := by
        rw [hC]; exact ((Prime.coprime_iff_not_dvd hpZ).mpr h2).pow_left
      exact Or.inl (hcop.dvd_of_dvd_mul_right prod)
    · have hcop : IsCoprime (c : ℤ) ((a : ℤ) * b' - a' * b) := by
        rw [hC]; exact ((Prime.coprime_iff_not_dvd hpZ).mpr h1).pow_left
      exact Or.inr (hcop.dvd_of_dvd_mul_left prod)
  rcases split with h | h
  · have h2 := MarkovPrimePower.dvd_sq hp hp2 hk a b a' b' c hC E E' na na' h
    have h0 : (a : ℤ) * b' - a' * b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      rw [abs_lt]
      have u : (a : ℤ) * b' < (c : ℤ) ^ 2 := by
        rw [sq]; exact mul_lt_mul'' AC BC' A0.le B0'.le
      have v : (a' : ℤ) * b < (c : ℤ) ^ 2 := by
        rw [sq]; exact mul_lt_mul'' AC' BC A0'.le B0.le
      have w : 0 < (a : ℤ) * b' := mul_pos A0 B0'
      have z : 0 < (a' : ℤ) * b := mul_pos A0' B0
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
    have hd : (c : ℤ) ∣ (a : ℤ) * (3 * a' * c - b') - a' * b := by
      have : (a : ℤ) * (3 * a' * c - b') - a' * b = c * (3 * a * a') - ((a : ℤ) * b' + a' * b) := by ring
      rw [this]; exact dvd_sub (dvd_mul_right _ _) h
    have h2 := MarkovPrimePower.dvd_sq hp hp2 hk a b a' (3 * a' * c - b') c hC E E2 na na' hd
    have h0 : (a : ℤ) * (3 * a' * c - b') - a' * b = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h2
      have s : 4 * ((a : ℤ) * a') ≤ c := by
        have x : 4 * (a : ℤ) ^ 2 ≤ c := by exact_mod_cast h4
        have y : 4 * (a' : ℤ) ^ 2 ≤ c := by exact_mod_cast h4'
        nlinarith [sq_nonneg ((a : ℤ) - a')]
      have u : (a : ℤ) * b' ≤ a * a' * c := by
        have : (b' : ℤ) ≤ a' * c := le_trans BC'.le (le_mul_of_one_le_left (by omega) (by omega))
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this A0.le
      have v : (a' : ℤ) * b ≤ a * a' * c := by
        have : (b : ℤ) ≤ a * c := le_trans BC.le (le_mul_of_one_le_left (by omega) (by omega))
        have := mul_le_mul_of_nonneg_left this A0'.le
        have e : (a' : ℤ) * (a * c) = a * a' * c := by ring
        omega
      have w : 0 < (a : ℤ) * a' * c := mul_pos (mul_pos A0 A0') (by omega)
      have t : 4 * ((a : ℤ) * a' * c) ≤ (c : ℤ) ^ 2 := by
        have := mul_le_mul_of_nonneg_right s (show (0 : ℤ) ≤ c by omega)
        have e1 : 4 * ((a : ℤ) * a') * c = 4 * (a * a' * c) := by ring
        have e2 : (c : ℤ) * c = c ^ 2 := by ring
        omega
      have e : (a : ℤ) * (3 * a' * c - b') - a' * b = 3 * (a * a' * c) - a * b' - a' * b := by ring
      have p1 : 0 < (a : ℤ) * b' := mul_pos A0 B0'
      have p2 : 0 < (a' : ℤ) * b := mul_pos A0' B0
      have p3 : 0 < (c : ℤ) ^ 2 := pow_pos (by omega) 2
      rw [e, abs_lt]
      constructor <;> omega
    have u : (a : ℤ) * b' < a * a' * c := by
      have : (b' : ℤ) < a' * c := lt_of_lt_of_le BC' (le_mul_of_one_le_left (by omega) (by omega))
      rw [mul_assoc]; exact mul_lt_mul_of_pos_left this A0
    have v : (a' : ℤ) * b < a * a' * c := by
      have : (b : ℤ) < a * c := lt_of_lt_of_le BC (le_mul_of_one_le_left (by omega) (by omega))
      have := mul_lt_mul_of_pos_left this A0'
      have e : (a' : ℤ) * (a * c) = a * a' * c := by ring
      omega
    have w : 0 < (a : ℤ) * a' * c := mul_pos (mul_pos A0 A0') (by omega)
    have e : (a : ℤ) * (3 * a' * c - b') - a' * b = 3 * (a * a' * c) - a * b' - a' * b := by ring
    omega
