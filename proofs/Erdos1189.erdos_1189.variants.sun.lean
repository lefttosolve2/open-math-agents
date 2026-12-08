import FormalConjectures.ErdosProblems.«1189»

section
open Erdos1189 Finset
open Nat (dvd_prime_pow prime_two)
open Int (modEq_iff_dvd modEq_zero_iff_dvd)

private lemma av (b : ℕ → ℤ) : ∀ n, ∃ r : ℤ, ∀ k < n, ¬ r ≡ b k [ZMOD (2 : ℤ) ^ (k + 1)]
  | 0 => ⟨0, by simp⟩
  | n + 1 => by
    obtain ⟨r, hr⟩ := av b n
    by_cases h : r ≡ b n [ZMOD (2 : ℤ) ^ (n + 1)]
    · refine ⟨r + 2 ^ n, fun k hk hz => ?_⟩
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
      · exact hr k hlt ((Int.add_modEq_right.of_dvd (pow_dvd_pow 2 hlt)).symm.trans hz)
      · have hle := Int.le_of_dvd (by positivity) (by simpa using modEq_iff_dvd.1 (h.trans hz.symm) : (2 : ℤ) ^ (k + 1) ∣ 2 ^ k)
        rw [pow_succ] at hle; linarith [show (0 : ℤ) < 2 ^ k by positivity]
    · exact ⟨r, fun k hk => (lt_or_eq_of_le (Nat.le_of_lt_succ hk)).elim (hr k) (· ▸ h)⟩

private lemma cd (z : ℤ) : ∀ n, (∃ k < n, z ≡ (2 : ℤ) ^ k [ZMOD (2 : ℤ) ^ (k + 1)]) ∨ (2 : ℤ) ^ n ∣ z
  | 0 => .inr (by simp)
  | n + 1 => by
    rcases cd z n with ⟨k, hk, hz⟩ | ⟨q, rfl⟩
    · exact .inl ⟨k, by omega, hz⟩
    · rcases Int.even_or_odd q with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact .inr ⟨r, by ring⟩
      · exact .inl ⟨n, Nat.lt_succ_self n, modEq_iff_dvd.2 ⟨-r, by rw [pow_succ]; ring⟩⟩

theorem OMA.solution : type_of% @Erdos1189.erdos_1189.variants.sun := fun p hp ⟨m₀, hm₀⟩ => by
  set n := p - 1; have hp2 : p ≠ 2 := by omega
  have hn : p = n + 1 := by have := hp.two_le; omega
  have hnd k (h : p ∣ 2 ^ k) : False := hp2 (Nat.prime_eq_prime_of_dvd_pow hp prime_two h)
  have hcop k : (2 ^ k).Coprime p := (hp.coprime_iff_not_dvd.2 (hnd k)).symm
  obtain ⟨y, hy⟩ := Int.mod_coprime (hcop n)
  have hy' : (2 : ℤ) ^ n * y ≡ 1 [ZMOD p] := by exact_mod_cast hy
  have hmem m : m ∈ {d ∈ (2 ^ n * p).divisors | 1 < d} ↔ (∃ k < n, m = 2 ^ (k + 1)) ∨ (∃ i ≤ n, m = 2 ^ i * p) := by
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, -⟩, hm⟩
      by_cases hpm : p ∣ m
      · obtain ⟨d, rfl⟩ := hpm
        obtain ⟨i, hi, rfl⟩ := (dvd_prime_pow prime_two).1 ((mul_dvd_mul_iff_right hp.ne_zero).1 (by simpa [mul_comm] using hd))
        exact .inr ⟨i, hi, mul_comm _ _⟩
      · obtain ⟨i, hi, rfl⟩ := (dvd_prime_pow prime_two).1 (((hp.coprime_iff_not_dvd.2 hpm).symm).dvd_of_dvd_mul_right hd)
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := i) (by rintro rfl; simp at hm)
        exact .inl ⟨k, by omega, rfl⟩
    · have hne : 2 ^ n * p ≠ 0 := mul_ne_zero (by positivity) hp.ne_zero
      rintro (⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩)
      · exact ⟨⟨(pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _), hne⟩, one_lt_pow₀ (by decide) (Nat.succ_ne_zero k)⟩
      · exact ⟨⟨mul_dvd_mul_right (pow_dvd_pow 2 hi) p, hne⟩, hp.one_lt.trans_le (Nat.le_mul_of_pos_left p (by positivity))⟩
  refine ⟨⟨fun m hm => (mem_filter.1 hm).2, fun m => if p ∣ m then (2 : ℤ) ^ n * y * (m.factorization 2 : ℤ) else ((m / 2 : ℕ) : ℤ), fun z => ?_⟩, fun N hN ⟨_, a, ha⟩ => ?_⟩
  · rcases cd z n with ⟨k, hk, hz⟩ | h2z
    · refine ⟨2 ^ (k + 1), (hmem _).2 (.inl ⟨k, hk, rfl⟩), ?_⟩
      dsimp only; rw [if_neg (hnd (k + 1)), show 2 ^ (k + 1) / 2 = 2 ^ k by rw [pow_succ, Nat.mul_div_cancel _ Nat.two_pos]]; exact_mod_cast hz
    · set t := (z % (p : ℤ)).toNat; have hpz : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
      have ht : t < p := by have := Int.emod_lt_of_pos z (by exact_mod_cast hp.pos : (0 : ℤ) < p); have := Int.emod_nonneg z hpz; omega
      have hfac : (2 ^ t * p).factorization 2 = t := by
        rw [Nat.factorization_mul (by positivity) hp.ne_zero, Finsupp.add_apply, Nat.Prime.factorization_pow prime_two, hp.factorization]; simp [hp2]
      refine ⟨2 ^ t * p, (hmem _).2 (.inr ⟨t, by omega, rfl⟩), ?_⟩
      dsimp only; rw [if_pos (dvd_mul_left p _), hfac]
      have h1 : z ≡ (2 : ℤ) ^ n * y * t [ZMOD (2 : ℤ) ^ t] :=
        (modEq_zero_iff_dvd.2 ((pow_dvd_pow (2 : ℤ) (by omega)).trans h2z)).trans
          (modEq_zero_iff_dvd.2 ((pow_dvd_pow (2 : ℤ) (by omega)).trans (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))).symm
      have h2 : z ≡ (2 : ℤ) ^ n * y * t [ZMOD p] :=
        (show z ≡ (t : ℤ) [ZMOD p] by change z % p = (t : ℤ) % p; rw [Int.toNat_of_nonneg (Int.emod_nonneg z hpz), Int.emod_emod]).trans (by simpa using (hy'.mul_right (t : ℤ)).symm)
      exact_mod_cast (Int.modEq_and_modEq_iff_modEq_mul (by simpa using hcop t)).1 ⟨h1, h2⟩
  · obtain ⟨m, hm, hmN⟩ := (ssubset_iff_of_subset hN.subset).1 hN
    have ⟨r, j, hj, hr, hside⟩ : ∃ (r : ℤ) (j : ℕ), j < p ∧
        (∀ k < n, 2 ^ (k + 1) ∈ N → ¬ r ≡ a (2 ^ (k + 1)) [ZMOD (2 : ℤ) ^ (k + 1)]) ∧ (2 ^ j * p ∈ N → ¬ r ≡ a (2 ^ j * p) [ZMOD (2 : ℤ) ^ j]) := by
      rcases (hmem m).1 hm with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩
      · obtain ⟨r, hr⟩ := av (fun k => if k = i then a (2 ^ n * p) else a (2 ^ (k + 1))) n
        refine ⟨r, n, by omega, fun k hk hkN => by simpa [show k ≠ i from fun e => hmN (e ▸ hkN)] using hr k hk, fun _ hz => ?_⟩
        have hri := hr i hi; simp at hri; exact hri (hz.of_dvd (pow_dvd_pow (2 : ℤ) (by omega)))
      · obtain ⟨r, hr⟩ := av (fun k => a (2 ^ (k + 1))) n; exact ⟨r, i, by omega, fun k hk _ => hr k hk, fun hiN => (hmN hiN).elim⟩
    obtain ⟨t, ht, hnt⟩ := exists_mem_notMem_of_card_lt_card
      (card_image_le.trans_lt (by simp [card_erase_of_mem (mem_range.2 hj)]; omega) :
        #(((range p).erase j).image fun i => (a (2 ^ i * p) % (p : ℤ)).toNat) < #(range p))
    let z : ℤ := r + (2 : ℤ) ^ n * y * ((t : ℤ) - r)
    have hzr : z ≡ r [ZMOD (2 : ℤ) ^ n] := modEq_iff_dvd.2 ⟨-(y * ((t : ℤ) - r)), by dsimp [z]; ring⟩
    have hzt : z ≡ (t : ℤ) [ZMOD p] := by simpa [z, add_sub_cancel] using (hy'.mul_right ((t : ℤ) - r)).add_left r
    obtain ⟨d, hd, hzd⟩ := ha z
    rcases (hmem d).1 (hN.subset hd) with ⟨k, hk, rfl⟩ | ⟨i, hi, rfl⟩
    · exact hr k hk hd ((hzr.of_dvd (pow_dvd_pow (2 : ℤ) (by omega))).symm.trans (by exact_mod_cast hzd))
    · push_cast at hzd
      by_cases hij : i = j
      · subst hij; exact hside hd ((hzr.of_dvd (pow_dvd_pow (2 : ℤ) hi)).symm.trans (hzd.of_mul_right _))
      · refine hnt (mem_image.2 ⟨i, mem_erase.2 ⟨hij, mem_range.2 (by omega)⟩, ?_⟩)
        rw [← (hzt.symm.trans (hzd.of_mul_left _)).eq, Int.emod_eq_of_lt (by positivity) (by exact_mod_cast mem_range.1 ht)]; simp

end
