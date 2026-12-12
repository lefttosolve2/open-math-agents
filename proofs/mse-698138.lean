import OMAStatements.S_mse_698138
import Mathlib

/-!
# Factor criterion for a twin prime pair (MSE 698138)

Shows that for `k > 0`, `6*k - 1` or `6*k + 1` fails to be prime in `ℤ` iff it
factors into two integers `≥ 5` congruent to `±1 mod 6`, which is equivalent to
the four excluded forms for `k`.
-/

private lemma not_prime_of_mul_ge_two {p q : ℤ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ¬ Prime (p * q) := by
  intro hpr
  rcases hpr.dvd_or_dvd dvd_rfl with hp_dvd | hq_dvd
  · have : p * q ≤ p := Int.le_of_dvd (by omega) hp_dvd
    nlinarith
  · have : p * q ≤ q := Int.le_of_dvd (by omega) hq_dvd
    nlinarith

private lemma exists_factors_of_not_prime {n : ℤ} (hn2 : 2 ≤ n) (hn : ¬ Prime n) :
    ∃ u v : ℤ, 2 ≤ u ∧ 2 ≤ v ∧ n = u * v := by
  have hn_nat_not : ¬ n.natAbs.Prime := fun hnp => hn (Int.prime_iff_natAbs_prime.mpr hnp)
  have hge2 : 2 ≤ n.natAbs := by omega
  obtain ⟨u, hu_dvd, hu2, hult⟩ := Nat.exists_dvd_of_not_prime2 hge2 hn_nat_not
  obtain ⟨v, hv⟩ := hu_dvd
  have hv2 : 2 ≤ v := by
    by_contra hlt
    have hv1 : v ≤ 1 := Nat.le_of_not_lt hlt
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv1 with rfl | rfl
    · simp at hv; omega
    · simp at hv; omega
  have hcast : n = (u : ℤ) * (v : ℤ) := by
    have : (n.natAbs : ℤ) = (u : ℤ) * (v : ℤ) := by exact_mod_cast hv
    omega
  exact ⟨u, v, by omega, by omega, hcast⟩

private lemma mod_six_of_mul {u v : ℤ}
    (hcop : (u * v) % 6 = 1 ∨ (u * v) % 6 = 5) :
    (u % 6 = 1 ∨ u % 6 = 5) ∧ (v % 6 = 1 ∨ v % 6 = 5) := by
  have hu2 : (u * v) % 2 = 1 := by omega
  have hu3 : (u * v) % 3 ≠ 0 := by omega
  have hu_mod2 : u % 2 ≠ 0 := fun h => by
    have : (u * v) % 2 = ((u % 2) * (v % 2)) % 2 := Int.mul_emod u v 2
    rw [h] at this; omega
  have hv_mod2 : v % 2 ≠ 0 := fun h => by
    have : (u * v) % 2 = ((u % 2) * (v % 2)) % 2 := Int.mul_emod u v 2
    rw [h] at this; omega
  have hu_mod3 : u % 3 ≠ 0 := fun h => by
    have : (u * v) % 3 = ((u % 3) * (v % 3)) % 3 := Int.mul_emod u v 3
    rw [h] at this; omega
  have hv_mod3 : v % 3 ≠ 0 := fun h => by
    have : (u * v) % 3 = ((u % 3) * (v % 3)) % 3 := Int.mul_emod u v 3
    rw [h] at this; omega
  omega

theorem OMA.solution : type_of% @OMA.S_mse_698138.main := by
  intro k hk
  constructor
  · intro ⟨hm, hp⟩ hex
    rcases hex with ⟨a, b, ha, hb, hform⟩
    rcases hform with rfl | rfl | rfl | rfl
    · have hfac : 6 * (6 * a * b + a + b) + 1 = (6 * a + 1) * (6 * b + 1) := by ring
      rw [hfac] at hp
      exact not_prime_of_mul_ge_two (by omega) (by omega) hp
    · have hfac : 6 * (6 * a * b - a - b) + 1 = (6 * a - 1) * (6 * b - 1) := by ring
      rw [hfac] at hp
      exact not_prime_of_mul_ge_two (by omega) (by omega) hp
    · have hfac : 6 * (6 * a * b + a - b) - 1 = (6 * a - 1) * (6 * b + 1) := by ring
      rw [hfac] at hm
      exact not_prime_of_mul_ge_two (by omega) (by omega) hm
    · have hfac : 6 * (6 * a * b - a + b) - 1 = (6 * a + 1) * (6 * b - 1) := by ring
      rw [hfac] at hm
      exact not_prime_of_mul_ge_two (by omega) (by omega) hm
  · intro hnot
    by_contra hnot'
    rw [not_and_or] at hnot'
    rcases hnot' with hm | hp
    · obtain ⟨u, v, hu, hv, huv⟩ := exists_factors_of_not_prime (by omega) hm
      have hmod6 : (u * v) % 6 = 5 := by omega
      obtain ⟨hu6, hv6⟩ := mod_six_of_mul (Or.inr hmod6)
      have hmul6 : (u * v) % 6 = ((u % 6) * (v % 6)) % 6 := Int.mul_emod u v 6
      rcases hu6 with hu1 | hu5 <;> rcases hv6 with hv1 | hv5
      · rw [hu1, hv1] at hmul6; omega
      · refine hnot ⟨u / 6, (v + 1) / 6, by omega, by omega, Or.inr (Or.inr (Or.inr ?_))⟩
        have hu_eq : u = 6 * (u / 6) + 1 := by omega
        have hv_eq : v = 6 * ((v + 1) / 6) - 1 := by omega
        nlinarith
      · refine hnot ⟨(u + 1) / 6, v / 6, by omega, by omega, Or.inr (Or.inr (Or.inl ?_))⟩
        have hu_eq : u = 6 * ((u + 1) / 6) - 1 := by omega
        have hv_eq : v = 6 * (v / 6) + 1 := by omega
        nlinarith
      · rw [hu5, hv5] at hmul6; omega
    · obtain ⟨u, v, hu, hv, huv⟩ := exists_factors_of_not_prime (by omega) hp
      have hmod6 : (u * v) % 6 = 1 := by omega
      obtain ⟨hu6, hv6⟩ := mod_six_of_mul (Or.inl hmod6)
      have hmul6 : (u * v) % 6 = ((u % 6) * (v % 6)) % 6 := Int.mul_emod u v 6
      rcases hu6 with hu1 | hu5 <;> rcases hv6 with hv1 | hv5
      · refine hnot ⟨u / 6, v / 6, by omega, by omega, Or.inl ?_⟩
        have hu_eq : u = 6 * (u / 6) + 1 := by omega
        have hv_eq : v = 6 * (v / 6) + 1 := by omega
        nlinarith
      · rw [hu1, hv5] at hmul6; omega
      · rw [hu5, hv1] at hmul6; omega
      · refine hnot ⟨(u + 1) / 6, (v + 1) / 6, by omega, by omega, Or.inr (Or.inl ?_)⟩
        have hu_eq : u = 6 * ((u + 1) / 6) - 1 := by omega
        have hv_eq : v = 6 * ((v + 1) / 6) - 1 := by omega
        nlinarith
