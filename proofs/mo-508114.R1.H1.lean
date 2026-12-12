import OMAReductions.R_mo_508114_R1
import Mathlib.Algebra.IsPrimePow
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquarePrimePowers508114

theorem two_power_of_even {e : ℕ} (h : IsPrimePow e) (he : Even e) :
    ∃ k : ℕ, 0 < k ∧ e = 2^k := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff e).mp h
  have hd : 2 ∣ p := Nat.prime_two.dvd_of_dvd_pow (even_iff_two_dvd.mp he)
  obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd
  exact ⟨k, hk, rfl⟩

theorem base_of_prime_power_square {a p : ℕ} (hp : p.Prime) (hd : p ∣ a)
    (ha : IsPrimePow (a^2)) : ∃ k : ℕ, a = p^k := by
  obtain ⟨q, k, hq, _, he⟩ := (isPrimePow_nat_iff _).mp ha
  have hqp : p ∣ q := hp.dvd_of_dvd_pow (he.symm ▸ dvd_pow hd (by decide : 2 ≠ 0))
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hp hq).mp hqp
  have had : a ∣ p^k := he.symm ▸ dvd_pow (dvd_refl a) (by decide : 2 ≠ 0)
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp had
  exact ⟨j, hj⟩

theorem odd_of_odd_square {a : ℕ} (h : Odd (a^2)) : Odd a := by
  rw [Nat.odd_iff] at h ⊢
  have hp := Nat.pow_mod a 2 2
  have ha := Nat.mod_lt a (by decide : 0 < 2)
  by_contra hn
  have h0 : a % 2 = 0 := by omega
  rw [h0] at hp
  norm_num at hp
  omega

theorem factor_two_power {a b k : ℕ} (ha : Odd a) (hb : Odd b) (hbpos : 0 < b)
    (hab : b ≤ a) (hs : a^2 = b^2 + 2^k) :
    ∃ t : ℕ, a = 2^t+1 ∧ b+1 = 2^t := by
  have hfactor : (a-b)*(a+b) = 2^k := by
    rw [Nat.sub_mul, show a*(a+b) = a^2+a*b by ring, show b*(a+b) = b^2+a*b by ring]
    rw [Nat.add_sub_add_right]
    exact Nat.sub_eq_of_eq_add' hs
  obtain ⟨i, _, hi⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hfactor ▸ dvd_mul_right (a-b) (a+b))
  obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp (hfactor ▸ dvd_mul_left (a+b) (a-b))
  rw [Nat.odd_iff] at ha hb
  have hi1 : 1 ≤ i := by
    by_contra! h
    have : i = 0 := by omega
    rw [this, pow_zero] at hi
    omega
  have hij : i < j := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by rw [← hi, ← hj]; omega)
  have hi' : i = 1 := by
    by_contra h
    have h4a : 4 ∣ a-b := by
      rw [hi]; exact pow_dvd_pow 2 (show 2 ≤ i by omega)
    have h4b : 4 ∣ a+b := by
      rw [hj]; exact pow_dvd_pow 2 (show 2 ≤ j by omega)
    obtain ⟨x, hx⟩ := h4a
    obtain ⟨y, hy⟩ := h4b
    omega
  let t := j-1
  have hu : j = t+1 := by dsimp [t]; omega
  rw [hu, pow_succ] at hj
  rw [hi'] at hi
  norm_num at hi
  exact ⟨t, by omega, by omega⟩

theorem two_mod_three (t : ℕ) : 2^t % 3 = if t%2=0 then 1 else 2 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h h' h'
    · omega
    · decide
    · decide
    · omega

theorem three_mod_eight (t : ℕ) : 3^t % 8 = if t%2=0 then 1 else 3 := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [pow_succ, Nat.mul_mod, ih]
    split_ifs with h h' h'
    · omega
    · decide
    · decide
    · omega

theorem small_parameters {a b t : ℕ} (ha : a = 2^t+1) (hb : b+1 = 2^t)
    (hpa : IsPrimePow (a^2)) (hpb : IsPrimePow (b^2)) : t = 2 ∨ t = 3 := by
  have hb1 := hpb.one_lt
  by_contra hn
  have ht4 : 4 ≤ t := by
    by_contra! h
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 by omega) with rfl | rfl | rfl | rfl
    · have h0 : b = 0 := by norm_num at hb; omega
      simpa [h0] using hb1
    · have h1 : b = 1 := by norm_num at hb; omega
      simpa [h1] using hb1
    · exact hn (Or.inl rfl)
    · exact hn (Or.inr rfl)
  have h8 : 2^t % 8 = 0 := Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 (show 3 ≤ t by omega))
  have h3 := two_mod_three t
  by_cases hev : t % 2 = 0
  · rw [if_pos hev] at h3
    have hd : 3 ∣ b := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨j, hj⟩ := base_of_prime_power_square (by decide : Nat.Prime 3) hd hpb
    have hm := three_mod_eight j
    rw [← hj] at hm
    split_ifs at hm <;> omega
  · rw [if_neg hev] at h3
    have hd : 3 ∣ a := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    obtain ⟨j, hj⟩ := base_of_prime_power_square (by decide : Nat.Prime 3) hd hpa
    have hm := three_mod_eight j
    rw [← hj] at hm
    have hj2 : j%2=0 := by by_contra h; rw [if_neg h] at hm; omega
    let r := 3^(j/2)
    have hj' : j = (j/2)*2 := by omega
    have hr : r^2 = 1^2 + 2^t := by
      change (3^(j/2))^2 = _
      rw [← pow_mul, ← hj', ← hj, ha]
      omega
    have hro : Odd r := (by decide : Odd (3:ℕ)).pow
    have hrpos : 1 ≤ r := pow_pos (by decide : 0 < (3:ℕ)) _
    obtain ⟨i, hi, hi'⟩ := factor_two_power hro (by decide) (by decide) hrpos hr
    have hR : r = 3 := by omega
    rw [hR] at hr
    have ht := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) ht4
    norm_num at hr ht
    omega

theorem odd_sq_mod_four {n : ℕ} (hn : Odd n) : n^2 % 4 = 1 := by
  rw [Nat.odd_iff] at hn
  rw [Nat.pow_mod]
  have hn4 := Nat.mod_lt n (by decide : 0 < 4)
  have hm : n%4%2=n%2 := Nat.mod_mod_of_dvd n (by decide : 2 ∣ 4)
  have ht : n%4=1 ∨ n%4=3 := by omega
  rcases ht with h | h <;> rw [h] <;> decide

end SquarePrimePowers508114

open SquarePrimePowers508114

theorem OMA.solution : OMA.R_mo_508114_R1.H1 := by
  intro e u v he hev hu huo hv hvo hus hvs
  obtain ⟨k, hk, rfl⟩ := two_power_of_even he hev
  obtain ⟨b, rfl⟩ := (isSquare_iff_exists_sq u).mp hus
  obtain ⟨a, rfl⟩ := (isSquare_iff_exists_sq v).mp hvs
  have hao := odd_of_odd_square hvo
  have hbo := odd_of_odd_square huo
  have hab : 0 < b := hbo.pos
  constructor
  · intro h
    change 2^k + b^2 = a^2 at h
    have hba : b ≤ a := by
      by_contra! hh
      have hlt : a^2 < b^2 := Nat.pow_lt_pow_left hh (by decide)
      exact hlt.not_ge (h ▸ Nat.le_add_left (b^2) (2^k))
    obtain ⟨t, ht, ht'⟩ := factor_two_power hao hbo hab hba (by simpa only [Nat.add_comm] using h.symm)
    rcases small_parameters ht ht' hv hu with rfl | rfl
    · have ha : a = 5 := by omega
      have hb : b = 3 := by omega
      subst a; subst b
      norm_num at h ⊢
      omega
    · have ha : a = 9 := by omega
      have hb : b = 7 := by omega
      subst a; subst b
      norm_num at h ⊢
      omega
  · intro h
    have hmod : 2^k % 4 = 2 := by
      rw [← h, Nat.add_mod, odd_sq_mod_four hao, odd_sq_mod_four hbo]
    by_cases hk' : 2 ≤ k
    · have hd : 4 ∣ 2^k := pow_dvd_pow 2 hk'
      rw [Nat.mod_eq_zero_of_dvd hd] at hmod
      omega
    · have h1 : k = 1 := by omega
      rw [h1, pow_one] at h
      have h2 := hu.one_lt
      have h3 := hv.one_lt
      omega
