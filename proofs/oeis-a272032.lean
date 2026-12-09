import OMAStatements.S_oeis_a272032
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic

namespace OMA.P_oeis_a272032

open OMA.S_oeis_a272032

private lemma main_aux {q r n : ℕ} (hn : 1 ≤ n) (hqr : 0 < q + r) (hbound : q + r < 2 * n)
    (hdvd : (q + r) ∣ (q ^ n + r ^ n)) (hp : ((q ^ n + r ^ n) / (q + r)).Prime) : n.Prime := by
  by_cases hn1 : n = 1
  · subst hn1; simp only [pow_one, Nat.div_self hqr] at hp; exact (Nat.not_prime_one hp).elim
  by_cases hn2 : n = 2
  · rw [hn2]; decide
  have hn3 : 3 ≤ n := by omega
  have hnp {g : ℕ} (hg : (g ^ (n - 1)).Prime) : False := by
    rcases le_or_gt g 1 with h | h
    · interval_cases g <;> simp [zero_pow (by omega : n - 1 ≠ 0), Nat.not_prime_zero, Nat.not_prime_one] at hg
    · rw [show n - 1 = (n - 2) + 1 by omega, pow_succ] at hg
      have : 1 < g ^ (n - 2) := Nat.one_lt_pow (by omega) h
      rcases Nat.prime_mul_iff.mp hg with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  rcases eq_or_ne q 0 with hq0 | hq0
  · simp only [hq0, zero_add, zero_pow (by omega : n ≠ 0)] at hp
    rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by omega)] at hp
    exact (hnp hp).elim
  rcases eq_or_ne r 0 with hr0 | hr0
  · simp only [hr0, add_zero, zero_pow (by omega : n ≠ 0)] at hp
    rw [show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by omega)] at hp
    exact (hnp hp).elim
  rcases eq_or_ne q r with hqr_eq | hne_qr
  · rw [hqr_eq, ← two_mul, ← two_mul, Nat.mul_div_mul_left _ _ (by omega : 0 < 2),
      show n = (n - 1) + 1 by omega, pow_succ, Nat.mul_div_cancel _ (by omega)] at hp
    exact (hnp hp).elim
  have hn_odd : Odd n := by
    by_contra hnot_odd
    obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp hnot_odd
    have hn4 : 4 ≤ n := by omega
    set g := Nat.gcd q r
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left r (by omega)
    set a := q / g; set b := r / g
    have hq_eq : g * a = q := Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)
    have hr_eq : g * b = r := Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h => hq0 (by rw [← hq_eq, h, mul_zero])
    have hb_pos : 0 < b := Nat.pos_of_ne_zero fun h => hr0 (by rw [← hr_eq, h, mul_zero])
    have hab_ne : a ≠ b := fun h => hne_qr (by rw [← hq_eq, ← hr_eq, h])
    set d := Nat.gcd (a + b) (a ^ n + b ^ n)
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ (by omega)
    have hd_le2 : d ≤ 2 := Nat.le_of_dvd (by norm_num) <| by
      have hd1 : d ∣ a + b := Nat.gcd_dvd_left _ _
      have hd2 : d ∣ a ^ n + b ^ n := Nat.gcd_dvd_right _ _
      have hd_2bn : d ∣ 2 * b ^ n := by
        have hn_even : n = 2 * m := by omega
        rw [← ZMod.natCast_eq_zero_iff] at hd1 hd2 ⊢; push_cast at hd1 hd2 ⊢
        rw [eq_neg_of_add_eq_zero_left hd1, hn_even, pow_mul, neg_sq, ← pow_mul, ← hn_even] at hd2
        linear_combination hd2
      have hcop : Nat.Coprime d b :=
        (Nat.coprime_comm.mp (Nat.coprime_add_self_right.mpr (Nat.coprime_div_gcd_div_gcd hg_pos).symm)).coprime_dvd_left hd1
      exact (hcop.pow_right n).dvd_of_dvd_mul_right hd_2bn
    set p := (q ^ n + r ^ n) / (q + r)
    have hgn : g ^ n = g * g ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega]
      rw [pow_succ, mul_comm]
    have hrel : (a + b) * p = g ^ (n - 1) * (a ^ n + b ^ n) :=
      mul_left_cancel₀ (by omega : g ≠ 0) <| by
        trans (q + r) * p
        · rw [← hq_eq, ← hr_eq]; ring
        · rw [Nat.mul_div_cancel' hdvd, ← hq_eq, ← hr_eq, mul_pow, mul_pow, hgn]; ring
    set s := (a + b) / d; set t := (a ^ n + b ^ n) / d
    have hs_eq : d * s = a + b := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have ht_eq : d * t = a ^ n + b ^ n := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have hst : s * p = g ^ (n - 1) * t :=
      mul_left_cancel₀ (by omega : d ≠ 0) <| by
        trans (a + b) * p
        · rw [← hs_eq]; ring
        · rw [hrel, ← ht_eq]; ring
    have hs_dvd : s ∣ g ^ (n - 1) :=
      (Nat.coprime_div_gcd_div_gcd hd_pos).dvd_of_dvd_mul_right ⟨p, hst.symm⟩
    have hp_eq : p = (g ^ (n - 1) / s) * t :=
      mul_left_cancel₀ (by nlinarith : s ≠ 0) <| by rw [hst, ← mul_assoc, Nat.mul_div_cancel' hs_dvd]
    have h16 : 16 ≤ a ^ n + b ^ n := by
      rcases (show 2 ≤ a ∨ 2 ≤ b by omega) with h | h
      · have := (Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right (by omega) hn4); omega
      · have := (Nat.pow_le_pow_left h 4).trans (Nat.pow_le_pow_right (by omega) hn4); omega
    have hf1 : g ^ (n - 1) / s = 1 := by
      rcases Nat.prime_mul_iff.mp (hp_eq ▸ hp) with ⟨_, _⟩ | ⟨_, h⟩ <;> nlinarith
    have hgs : g ^ (n - 1) = s := by rw [← Nat.mul_div_cancel' hs_dvd, hf1, mul_one]
    have hg2 : 2 ≤ g := by
      by_contra h; have hg1 : g = 1 := by omega
      rw [hg1, one_pow] at hgs
      have : 3 ≤ a + b := by omega
      nlinarith
    have h2n : ∀ k, 3 ≤ k → 2 * k ≤ 2 ^ k := fun k hk => by
      induction k, hk using Nat.le_induction with
      | base => norm_num
      | succ k _ ih => rw [pow_succ]; omega
    have hgn_le : g ^ n ≤ q + r := by
      rw [hgn, hgs, ← hq_eq, ← hr_eq, ← mul_add, ← hs_eq]
      exact Nat.mul_le_mul_left g (Nat.le_mul_of_pos_left s hd_pos)
    have := Nat.pow_le_pow_left hg2 n
    have := h2n n hn3
    omega
  by_contra hnotp
  set u := n.minFac
  have hu_prime : u.Prime := Nat.minFac_prime (by omega)
  have hu_dvd : u ∣ n := Nat.minFac_dvd n
  set v := n / u
  have huv : u * v = n := Nat.mul_div_cancel' hu_dvd
  have hu_odd : Odd u := hn_odd.of_dvd_nat hu_dvd
  have hv_odd : Odd v := hn_odd.of_dvd_nat ⟨u, by linarith⟩
  have hu3 : 3 ≤ u := by obtain ⟨_, _⟩ := hu_odd; have := hu_prime.two_le; omega
  have hv3 : 3 ≤ v := by
    have : v ≠ 1 := fun h => hnotp (by rw [h, mul_one] at huv; exact huv ▸ hu_prime)
    obtain ⟨_, _⟩ := hv_odd; omega
  have h1 : (q + r) ∣ (q ^ u + r ^ u) := hu_odd.nat_add_dvd_pow_add_pow q r
  have h2 : (q ^ u + r ^ u) ∣ (q ^ n + r ^ n) := by
    rw [← huv, pow_mul, pow_mul]; exact hv_odd.nat_add_dvd_pow_add_pow (q ^ u) (r ^ u)
  set A := (q ^ u + r ^ u) / (q + r); set B := (q ^ n + r ^ n) / (q ^ u + r ^ u)
  have hmul1 : (q + r) * A = q ^ u + r ^ u := Nat.mul_div_cancel' h1
  have hmul2 : (q ^ u + r ^ u) * B = q ^ n + r ^ n := Nat.mul_div_cancel' h2
  have hprod : (q ^ n + r ^ n) / (q + r) = A * B := by
    rw [← (show (q + r) * (A * B) = q ^ n + r ^ n by rw [← mul_assoc, hmul1, hmul2]),
      Nat.mul_div_right _ hqr]
  have hpow_lt {i j : ℕ} (hij : i < j) : q ^ i + r ^ i < q ^ j + r ^ j := by
    rcases (show 2 ≤ q ∨ 2 ≤ r by omega) with h | h
    · exact Nat.add_lt_add_of_lt_of_le (Nat.pow_lt_pow_right h hij) (Nat.pow_le_pow_right (by omega) hij.le)
    · exact Nat.add_lt_add_of_le_of_lt (Nat.pow_le_pow_right (by omega) hij.le) (Nat.pow_lt_pow_right h hij)
  have hlt1 : q + r < q ^ u + r ^ u := by simpa using hpow_lt (show 1 < u by omega)
  have hlt2 : q ^ u + r ^ u < q ^ n + r ^ n := hpow_lt (by nlinarith only [huv, hu3, hv3])
  have hA : 1 < A := by by_contra h; have := Nat.mul_le_mul_left (q + r) (show A ≤ 1 by omega); omega
  have hB : 1 < B := by by_contra h; have := Nat.mul_le_mul_left (q ^ u + r ^ u) (show B ≤ 1 by omega); omega
  rcases Nat.prime_mul_iff.mp (hprod ▸ hp) with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem prove_main : type_of% @OMA.S_oeis_a272032.main := by
  intro n hn; dsimp only; intro hqr hdvd hp
  have hbound : prevComp n + nextComp n < 2 * n := by
    obtain ⟨p, hp', hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have : sInf {p : ℕ | n < p ∧ p.Prime} ≤ p := Nat.sInf_le ⟨hlt, hp'⟩
    unfold prevComp nextComp; omega
  exact main_aux hn hqr hbound hdvd hp

end OMA.P_oeis_a272032

theorem OMA.solution : type_of% @OMA.S_oeis_a272032.main :=
  OMA.P_oeis_a272032.prove_main
