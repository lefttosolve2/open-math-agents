import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3

-- Step Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R3.H1: hypothesis H1 of reduction Erdos396.erdos_396.R3.H2.R2.H2.R1.H2.R2.H2.R3
-- Credit: @richardhazinski-create
-- H1 := ∀ p k n, p.Prime → k < n → p ^ (k + 1) ∣ n + 1 → ∑ i ∈ range (k + 1), v_p(n - i) ≤ k + 1
-- Proof: since (n - i) + (i + 1) = n + 1 ≡ 0 (mod p ^ (k + 1)) and i + 1 < p ^ (k + 1),
-- v_p(n - i) ≤ v_p(i + 1); summing gives v_p((k + 1)!), and Legendre's formula
-- (p - 1) * v_p(m!) = m - (digit sum) bounds it by k + 1.

namespace Erdos396H1

open Finset

theorem term_le (p k n i : ℕ) (hp : p.Prime) (hkn : k < n) (hdv : p ^ (k + 1) ∣ n + 1)
    (hi : i ≤ k) : padicValNat p (n - i) ≤ padicValNat p (i + 1) := by
  have : Fact p.Prime := ⟨hp⟩
  have hni : n - i ≠ 0 := by omega
  set v := padicValNat p (n - i) with hv
  set w := padicValNat p (i + 1) with hw
  have hpv : p ^ v ∣ n - i := pow_padicValNat_dvd
  have hlt : i + 1 < p ^ (k + 1) :=
    lt_of_le_of_lt (by omega : i + 1 ≤ k + 1) (Nat.lt_pow_self hp.one_lt)
  have he : p ^ (min v (k + 1)) ∣ i + 1 := by
    have h1 : p ^ (min v (k + 1)) ∣ n - i := (pow_dvd_pow p (min_le_left _ _)).trans hpv
    have h2 : p ^ (min v (k + 1)) ∣ n + 1 := (pow_dvd_pow p (min_le_right _ _)).trans hdv
    have := Nat.dvd_sub h2 h1
    rwa [show n + 1 - (n - i) = i + 1 by omega] at this
  have hle : min v (k + 1) ≤ w := (padicValNat_dvd_iff_le (by omega)).mp he
  by_cases hvk : v ≤ k + 1
  · rw [min_eq_left hvk] at hle; exact hle
  · exfalso
    rw [min_eq_right (by omega)] at hle
    have : p ^ (k + 1) ∣ i + 1 := (pow_dvd_pow p hle).trans pow_padicValNat_dvd
    have := Nat.le_of_dvd (by omega) this
    omega

theorem sum_fact (p : ℕ) (hp : p.Prime) (m : ℕ) :
    ∑ i ∈ range m, padicValNat p (i + 1) = padicValNat p m.factorial := by
  have : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    ring

theorem fact_le (p : ℕ) (hp : p.Prime) (m : ℕ) : padicValNat p m.factorial ≤ m := by
  have : Fact p.Prime := ⟨hp⟩
  have h := sub_one_mul_padicValNat_factorial (p := p) m
  have h1 : 1 ≤ p - 1 := by have := hp.two_le; omega
  have : padicValNat p m.factorial ≤ (p - 1) * padicValNat p m.factorial :=
    Nat.le_mul_of_pos_left _ h1
  omega

end Erdos396H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro p k n hp hkn hdv
  calc ∑ i ∈ Finset.range (k + 1), padicValNat p (n - i)
      ≤ ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1) :=
        Finset.sum_le_sum fun i hi =>
          Erdos396H1.term_le p k n i hp hkn hdv (by simpa [Nat.lt_succ_iff] using hi)
    _ = padicValNat p (k + 1).factorial := Erdos396H1.sum_fact p hp (k + 1)
    _ ≤ k + 1 := Erdos396H1.fact_le p hp (k + 1)
