import OMAStatements.S_mo_92710
import Mathlib.NumberTheory.Bernoulli

namespace OMA.S_mo_92710

open Finset

/-- For `p ≥ 3` prime and `i ≤ p - 3`, the denominator of `bernoulli i` is coprime to `p`. -/
lemma den_coprime {p i : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hi : i ≤ p - 3) :
    Nat.Coprime (bernoulli i).den p := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [bernoulli_zero]; simp
  rcases Nat.even_or_odd i with he | ho
  · obtain ⟨k, rfl⟩ := he
    rw [← two_mul]
    obtain ⟨m, hm⟩ := Bernoulli.vonStaudt_clausen k
    have hB : bernoulli (2 * k) = (m : ℚ) -
        ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), (1 : ℚ) / q := by
      rw [hm]; ring
    rw [hB, ← neg_sub, Rat.den_neg_eq_den, Rat.sub_intCast_den]
    rw [Nat.coprime_comm, hp.coprime_iff_not_dvd]
    intro hdvd
    have h1 : (∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
        (1 : ℚ) / q).den ∣ ∏ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
        ((1 : ℚ) / q).den := Finset.Rat.den_sum_dvd_prod_den _ _
    have h2 : (∏ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), ((1 : ℚ) / q).den)
        = ∏ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k), q := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [one_div, Rat.inv_natCast_den_of_pos (Nat.Prime.pos (Finset.mem_filter.mp hq).2.1)]
    rw [h2] at h1
    obtain ⟨q, hq, hpq⟩ := (Nat.prime_iff.mp hp).dvd_finsetProd_iff _ |>.mp (dvd_trans hdvd h1)
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    have hqmem : (q - 1) ∣ 2 * k := (Finset.mem_filter.mp hq).2.2
    rw [← hpq'] at hqmem
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega : 0 < 2 * k) hqmem
    have hi2 : 2 * k ≤ p - 3 := by omega
    omega
  · rcases Nat.lt_or_ge i 3 with hi3 | hi3
    · obtain ⟨kk, hkk⟩ := ho
      have hi1 : i = 1 := by omega
      subst hi1
      rw [bernoulli_one]
      have hd : (-1 / 2 : ℚ).den = 2 := by norm_num
      rw [hd]
      exact (Nat.coprime_primes (by norm_num : Nat.Prime 2) hp).mpr (by omega)
    · rw [bernoulli_eq_zero_of_odd ho (by omega)]
      simp

/-- The key congruence: for `p ≥ 3` prime and even `n` with `2 ≤ n ≤ p - 3`,
`p² ∣ ∑_{j=1}^p j^n ↔ p ∣ numerator of Bₙ`. -/
lemma key {p n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hn : Even n) (h2 : 2 ≤ n) (hnp : n ≤ p - 3) :
    (p ^ 2 ∣ ∑ j ∈ Finset.Icc 1 p, j ^ n) ↔ (p : ℤ) ∣ (bernoulli n).num := by
  have hp0 : 0 < p := hp.pos
  have hsum : ∑ j ∈ Finset.Icc 1 p, j ^ n = (∑ j ∈ range p, j ^ n) + p ^ n := by
    have h1 : Finset.Icc 1 p = (Finset.range (p + 1)).erase 0 := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]; omega
    have hmem : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (by omega)
    have h2' := Finset.sum_erase_add (Finset.range (p + 1)) (fun j => j ^ n) hmem
    rw [← h1] at h2'
    rw [Finset.sum_range_succ, Nat.zero_pow (by omega : 0 < n), add_zero] at h2'
    exact h2'
  rw [hsum]
  set S : ℕ := ∑ j ∈ range p, j ^ n with hS
  have hpp : p ^ 2 ∣ p ^ n := Nat.pow_dvd_pow p (by omega)
  rw [(Nat.dvd_add_iff_left hpp).symm]
  set D : ℕ := ∏ i ∈ range (n + 1), (bernoulli i).den with hD
  have hDcop : Nat.Coprime D p := by
    rw [hD]
    exact Nat.Coprime.prod_left fun i hi => den_coprime hp hp3 (by
      rw [Finset.mem_range] at hi; omega)
  have hpn1 : ¬ p ∣ (n + 1) := Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
  have hdenn : (bernoulli n).den ∣ D := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr (by omega))
  have hS' : (S : ℚ) = ∑ k ∈ range p, (k : ℚ) ^ n := by
    rw [hS, Nat.cast_sum]; simp [Nat.cast_pow]
  have hF1 : ((n + 1 : ℕ) : ℚ) * (∑ k ∈ range p, (k : ℚ) ^ n) =
      ∑ i ∈ range (n + 1), bernoulli i * ((n + 1).choose i : ℚ) * (p : ℚ) ^ (n + 1 - i) := by
    rw [sum_range_pow, ← Finset.sum_div]
    push_cast
    field_simp
  have hterm : ∀ i ∈ range (n + 1),
      (D : ℚ) * (bernoulli i * ((n + 1).choose i : ℚ) * (p : ℚ) ^ (n + 1 - i)) =
        (((n + 1).choose i : ℕ) : ℚ) * ((bernoulli i).num : ℚ) *
          (((D / (bernoulli i).den : ℕ)) : ℚ) * (p : ℚ) ^ (n + 1 - i) := by
    intro i hi
    have hden : (bernoulli i).den ∣ D := Finset.dvd_prod_of_mem _ hi
    have hden0 : ((bernoulli i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Rat.den_nz _)
    have hDcast : (D : ℚ) = ((bernoulli i).den : ℚ) * ((D / (bernoulli i).den : ℕ) : ℚ) := by
      rw [← Nat.cast_mul, Nat.mul_div_cancel' hden]
    nth_rewrite 1 [← Rat.num_div_den (bernoulli i)]
    rw [hDcast]
    field_simp
  have hF2 : (D : ℚ) * ((n + 1 : ℕ) : ℚ) * (S : ℚ) =
      ∑ i ∈ range (n + 1), (((n + 1).choose i : ℕ) : ℚ) * ((bernoulli i).num : ℚ) *
        ((D / (bernoulli i).den : ℕ) : ℚ) * (p : ℚ) ^ (n + 1 - i) := by
    calc (D : ℚ) * ((n + 1 : ℕ) : ℚ) * (S : ℚ)
        = (D : ℚ) * (((n + 1 : ℕ) : ℚ) * ∑ k ∈ range p, (k : ℚ) ^ n) := by rw [hS']; ring
      _ = (D : ℚ) * ∑ i ∈ range (n + 1), (bernoulli i * ((n + 1).choose i : ℚ) * (p : ℚ) ^ (n + 1 - i)) := by
          rw [hF1]
      _ = ∑ i ∈ range (n + 1), (D : ℚ) * (bernoulli i * ((n + 1).choose i : ℚ) * (p : ℚ) ^ (n + 1 - i)) :=
          Finset.mul_sum _ _ _
      _ = ∑ i ∈ range (n + 1), (((n + 1).choose i : ℕ) : ℚ) * ((bernoulli i).num : ℚ) *
          ((D / (bernoulli i).den : ℕ) : ℚ) * (p : ℚ) ^ (n + 1 - i) :=
          Finset.sum_congr rfl fun i hi => hterm i hi
  have hZ : (D * (n + 1) * S : ℤ) =
      ∑ i ∈ range (n + 1), ((n + 1).choose i * (bernoulli i).num * ((D / (bernoulli i).den : ℕ) : ℤ) *
        p ^ (n + 1 - i) : ℤ) := by
    refine Int.cast_injective (α := ℚ) ?_
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Nat.cast_pow]
    exact hF2
  rw [Finset.sum_range_succ] at hZ
  have hGn : ((n + 1).choose n * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ) *
      p ^ (n + 1 - n) : ℤ)
      = ((n + 1 : ℕ) : ℤ) * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ) * (p : ℤ) := by
    rw [Nat.choose_succ_self_right]
    have h1 : n + 1 - n = 1 := by omega
    rw [h1, pow_one]
  rw [hGn] at hZ
  have hrest : (p : ℤ) ^ 2 ∣ ∑ i ∈ range n, ((n + 1).choose i * (bernoulli i).num *
      ((D / (bernoulli i).den : ℕ) : ℤ) * p ^ (n + 1 - i) : ℤ) := by
    apply Finset.dvd_sum
    intro i hi
    rw [Finset.mem_range] at hi
    have he : 2 ≤ n + 1 - i := by omega
    exact dvd_mul_of_dvd_right (pow_dvd_pow (p : ℤ) he) _
  have hcong : (p : ℤ) ^ 2 ∣ (D * (n + 1) * S : ℤ) -
      (((n + 1 : ℕ) : ℤ) * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ) * (p : ℤ)) := by
    rw [hZ, add_sub_cancel_right]
    exact hrest
  have hcop2 : Nat.Coprime (p ^ 2) (D * (n + 1)) :=
    (hDcop.symm.pow_left 2).mul_right ((hp.coprime_iff_not_dvd.mpr hpn1).pow_left 2)
  have hstep1n : p ^ 2 ∣ S ↔ p ^ 2 ∣ D * (n + 1) * S :=
    ⟨fun h => h.mul_left (D * (n + 1)), hcop2.dvd_of_dvd_mul_left⟩
  have hstep1 : (p : ℤ) ^ 2 ∣ (S : ℤ) ↔ (p : ℤ) ^ 2 ∣ (D * (n + 1) * S : ℤ) := by
    exact_mod_cast hstep1n
  set X : ℤ := (D * (n + 1) * S : ℤ) with hX
  set Y : ℤ := ((n + 1 : ℕ) : ℤ) * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ) * (p : ℤ) with hY
  have hstep2 : (p : ℤ) ^ 2 ∣ X ↔ (p : ℤ) ^ 2 ∣ Y := by
    constructor
    · intro h
      have h_eq : Y = X - (X - Y) := by ring
      rw [h_eq]
      exact dvd_sub h hcong
    · intro h
      have h_eq : X = Y + (X - Y) := by ring
      rw [h_eq]
      exact dvd_add h hcong
  have hprime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hstep3 : (p : ℤ) ^ 2 ∣ Y ↔ (p : ℤ) ∣ (bernoulli n).num := by
    rw [hY, pow_two]
    rw [show (((n + 1 : ℕ) : ℤ) * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ) * (p : ℤ)) =
        (p : ℤ) * (((n + 1 : ℕ) : ℤ) * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ)) by ring]
    rw [mul_dvd_mul_iff_left (by exact_mod_cast hp0.ne')]
    constructor
    · intro h
      rcases hprime.dvd_mul.mp h with h1 | h2
      · rcases hprime.dvd_mul.mp h1 with h1a | h1b
        · rw [Int.natCast_dvd_natCast] at h1a
          exact absurd h1a hpn1
        · exact h1b
      · rw [Int.natCast_dvd_natCast] at h2
        have h5 : p ∣ (bernoulli n).den * (D / (bernoulli n).den) := h2.mul_left _
        rw [Nat.mul_div_cancel' hdenn] at h5
        exact absurd h5 (hp.coprime_iff_not_dvd.mp hDcop.symm)
    · intro h
      rw [show (((n + 1 : ℕ) : ℤ) * (bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ)) =
          ((n + 1 : ℕ) : ℤ) * ((bernoulli n).num * ((D / (bernoulli n).den : ℕ) : ℤ)) by ring]
      exact (h.mul_right _).mul_left _
  have hfinal : (p : ℤ) ^ 2 ∣ (S : ℤ) ↔ (p : ℤ) ∣ (bernoulli n).num := by
    rw [hstep1, hX, hstep2, hstep3]
  have hcast : (p ^ 2 ∣ S) ↔ ((p : ℤ) ^ 2 ∣ (S : ℤ)) := by
    rw [show ((p : ℤ) ^ 2) = ((p ^ 2 : ℕ) : ℤ) from by push_cast; ring]
    exact Int.natCast_dvd_natCast.symm
  rw [hcast]
  exact hfinal

end OMA.S_mo_92710

theorem OMA.solution : type_of% @OMA.S_mo_92710.main := by
  intro p hp hp3
  constructor
  · rintro ⟨k, hk, h2, hkp, hd⟩
    exact ⟨k, hk, h2, hkp, (OMA.S_mo_92710.key hp hp3 hk h2 hkp).mpr hd⟩
  · rintro ⟨n, hn, h2, hnp, hd⟩
    exact ⟨n, hn, h2, hnp, (OMA.S_mo_92710.key hp hp3 hn h2 hnp).mp hd⟩
