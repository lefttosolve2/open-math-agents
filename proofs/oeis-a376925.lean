import OMAStatements.S_oeis_a376925

/-!
Proof that a(2) = 9 for A376925. Pairwise coprimality and 3-smoothness force x = 1 or y = 1,
so y and y + 1 are a power of 2 and a power of 3; residues mod 80 and mod 8 bound them.
-/

namespace OMA.P_oeis_a376925

open OMA.S_oeis_a376925

lemma prime_le_three {q : ℕ} (hq : q.Prime) (h : q ≤ 3) : q = 2 ∨ q = 3 := by
  interval_cases q <;> first | omega | (norm_num at hq)

lemma two_or_three {m : ℕ} (hm : IsSmooth 3 m) {q : ℕ} (hq : q.Prime) (hd : q ∣ m) :
    q = 2 ∨ q = 3 :=
  prime_le_three hq (hm.2 q hq hd)

lemma dvd23 {m : ℕ} (hm : IsSmooth 3 m) (h2 : 2 ≤ m) : 2 ∣ m ∨ 3 ∣ m := by
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  rcases two_or_three hm hp hpd with rfl | rfl
  · exact Or.inl hpd
  · exact Or.inr hpd

lemma one_of {x y : ℕ} (hc : Nat.Coprime x y) (hx : IsSmooth 3 x) (hy : IsSmooth 3 y)
    (hs : IsSmooth 3 (x + y)) : x = 1 ∨ y = 1 := by
  have hx0 := hx.1
  have hy0 := hy.1
  by_contra hne
  have h2 : ¬ (2 ∣ x ∧ 2 ∣ y) := by
    rintro ⟨a, b⟩
    have := Nat.dvd_gcd a b
    rw [hc.gcd_eq_one] at this
    omega
  have h3 : ¬ (3 ∣ x ∧ 3 ∣ y) := by
    rintro ⟨a, b⟩
    have := Nat.dvd_gcd a b
    rw [hc.gcd_eq_one] at this
    omega
  have ax := dvd23 hx (by omega)
  have ay := dvd23 hy (by omega)
  have az := dvd23 hs (by omega)
  omega

lemma pow3_mod80 (b : ℕ) :
    3 ^ b % 80 = 1 ∨ 3 ^ b % 80 = 3 ∨ 3 ^ b % 80 = 9 ∨ 3 ^ b % 80 = 27 := by
  induction b with
  | zero => norm_num
  | succ n ih => rw [pow_succ]; omega

lemma pow2_mod80 (a : ℕ) (ha : 4 ≤ a) :
    2 ^ a % 80 = 16 ∨ 2 ^ a % 80 = 32 ∨ 2 ^ a % 80 = 64 ∨ 2 ^ a % 80 = 48 := by
  induction a, ha using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; omega

lemma key {y : ℕ} (hy : IsSmooth 3 y) (hy1 : IsSmooth 3 (y + 1)) : y + 1 ≤ 9 := by
  have hy0 := hy.1
  rcases Nat.even_or_odd y with he | ho
  · -- y even, so y + 1 = 3 ^ b and y = 2 ^ a
    have hb : y + 1 = 3 ^ (y + 1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      rcases two_or_three hy1 hd hdd with rfl | rfl
      · exfalso
        obtain ⟨k, hk⟩ := he
        omega
      · rfl
    set b := (y + 1).primeFactorsList.length with hbdef
    have hb1 : b ≠ 0 := by
      intro h0
      rw [h0, pow_zero] at hb
      omega
    have ha : y = 2 ^ y.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      rcases two_or_three hy hd hdd with rfl | rfl
      · rfl
      · exfalso
        have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 hb1
        omega
    set a := y.primeFactorsList.length with hadef
    by_contra hlt
    have ha4 : 4 ≤ a := by
      by_contra h
      have h8 : 2 ^ a ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8' : (2 : ℕ) ^ 3 = 8 := by norm_num
      omega
    have h1 := pow3_mod80 b
    have h2 := pow2_mod80 a ha4
    omega
  · -- y odd, so y = 3 ^ b and y + 1 = 2 ^ a
    have hb : y = 3 ^ y.primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      rcases two_or_three hy hd hdd with rfl | rfl
      · exfalso
        obtain ⟨k, hk⟩ := ho
        omega
      · rfl
    set b := y.primeFactorsList.length with hbdef
    have ha : y + 1 = 2 ^ (y + 1).primeFactorsList.length := by
      apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
      intro d hd hdd
      rcases two_or_three hy1 hd hdd with rfl | rfl
      · rfl
      · exfalso
        rcases Nat.eq_zero_or_pos b with h0 | hpos
        · rw [h0, pow_zero] at hb
          omega
        · have h3 : 3 ∣ 3 ^ b := dvd_pow_self 3 (by omega)
          omega
    set a := (y + 1).primeFactorsList.length with hadef
    by_contra hlt
    have ha3 : 3 ≤ a := by
      by_contra h
      have h8 : 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h8' : (2 : ℕ) ^ 2 = 4 := by norm_num
      omega
    have h1 := pow3_mod80 b
    have h2 : 2 ^ 3 ∣ 2 ^ a := pow_dvd_pow 2 ha3
    have h2' : (2 : ℕ) ^ 3 = 8 := by norm_num
    rw [h2'] at h2
    omega

lemma smooth_small {m : ℕ} (hm : m = 1 ∨ m = 8 ∨ m = 9) : IsSmooth 3 m := by
  refine ⟨by omega, fun q hq hd => ?_⟩
  have hq2 := hq.two_le
  have hqm := Nat.le_of_dvd (by omega) hd
  rcases hm with rfl | rfl | rfl <;> interval_cases q <;> first | omega | (norm_num at hq)

end OMA.P_oeis_a376925

open OMA.S_oeis_a376925 OMA.P_oeis_a376925 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376925.main := by
  have hp : Nat.nth Nat.Prime (2 - 1) = 3 := Nat.nth_prime_one_eq_three
  unfold Sums
  rw [hp]
  refine ⟨⟨8, 1, by norm_num, smooth_small (by omega), smooth_small (by omega),
    smooth_small (by omega), rfl⟩, ?_⟩
  rintro s ⟨x, y, hc, hx, hy, hs, rfl⟩
  rcases one_of hc hx hy hs with rfl | rfl
  · rw [add_comm] at hs ⊢
    exact key hy hs
  · exact key hx hs
