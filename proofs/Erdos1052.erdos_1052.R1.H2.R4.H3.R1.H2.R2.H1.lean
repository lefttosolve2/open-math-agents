import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R4.H3.R1.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R4.H3.R1.H2.R2
-- Credit: @596050
-- H1 := ∀ q e : ℕ, q.Prime → q ≠ 2 → Odd e → 3 ≤ e → ∃ p : ℕ, p.Prime ∧ p ∣ q ^ e + 1 ∧ ¬ p ∣ q + 1

/-!
Proof. Write `q ^ e + 1 = (q + 1) * Φ` with `Φ = 1 + q * (q - 1) * t`, which is odd. Suppose every
prime factor of `q ^ e + 1` divides `q + 1`. A prime `p ∣ Φ` is then odd, divides `q + 1` and not `q`,
so lifting the exponent gives `v_p(q ^ e + 1) = v_p(q + 1) + v_p(e)`, that is `v_p(Φ) = v_p(e)`.
Hence `Φ ∣ e` and `(q + 1) * Φ ≤ (q + 1) * e < q ^ e + 1 = (q + 1) * Φ`, a contradiction.
-/

namespace OMA.E1052ZsigStep

/-- `(q + 1) * e < q ^ e + 1` once `q ≥ 3` and `e ≥ 3`. -/
lemma size_lt (q : ℕ) (hq : 3 ≤ q) (e : ℕ) (he : 3 ≤ e) : (q + 1) * e < q ^ e + 1 := by
  induction e, he using Nat.le_induction with
  | base =>
    have h := Nat.mul_le_mul (Nat.mul_le_mul hq hq) (le_refl q)
    have h3 : q ^ 3 = q * q * q := by ring
    rw [h3]
    omega
  | succ n hn ih =>
    have hpow : q ≤ q ^ n := by
      calc q = q ^ 1 := (pow_one q).symm
        _ ≤ q ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    have hs : q ^ (n + 1) = q ^ n * q := pow_succ q n
    have h1 : q ^ n * 3 ≤ q ^ n * q := Nat.mul_le_mul le_rfl hq
    rw [hs]
    nlinarith [ih, hpow, h1]

/-- For odd `e`, `q ^ e + 1 = (q + 1) * Φ` with `Φ` odd. -/
lemma phi_exists (q e : ℕ) (hq3 : 3 ≤ q) (he : Odd e) :
    ∃ Φ : ℕ, q ^ e + 1 = (q + 1) * Φ ∧ Odd Φ := by
  obtain ⟨k, rfl⟩ := he
  obtain ⟨c, rfl⟩ : ∃ c, q = c + 1 := ⟨q - 1, by omega⟩
  have key : ∀ j : ℕ, ∃ t : ℕ,
      (c + 1) ^ (2 * j + 1) + 1 = (c + 1 + 1) * (1 + (c + 1) * c * t) := by
    intro j
    induction j with
    | zero => exact ⟨0, by ring⟩
    | succ j ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨1 + (c + 1) ^ 2 * t, ?_⟩
      have h2 : ((c + 1) ^ (2 * j + 1) + 1) * (c + 1) ^ 2
          = (c + 1 + 1) * (1 + (c + 1) * c * t) * (c + 1) ^ 2 := by
        rw [ht]
      have hpow : (c + 1) ^ (2 * (j + 1) + 1) = (c + 1) ^ (2 * j + 1) * (c + 1) ^ 2 := by
        ring
      rw [hpow]
      first
        | nlinarith [h2]
        | linarith [h2]
  obtain ⟨t, ht⟩ := key k
  refine ⟨1 + (c + 1) * c * t, ht, ?_⟩
  have h0 : Even ((c + 1) * c) := by
    rcases Nat.even_or_odd c with hc | hc
    · exact hc.mul_left (c + 1)
    · first
        | exact hc.add_one.mul_right c
        | exact (Nat.even_add_one.mpr (Nat.not_even_iff_odd.mpr hc)).mul_right c
  obtain ⟨r, hr⟩ := h0.mul_right t
  exact ⟨r, by omega⟩

end OMA.E1052ZsigStep

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R1_H2_R2.H1 := by
  intro q e hq hq2 he he3
  by_contra hcon
  push_neg at hcon
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  obtain ⟨Φ, hΦ, hΦodd⟩ := OMA.E1052ZsigStep.phi_exists q e hq3 he
  have he0 : e ≠ 0 := by omega
  have hΦ0 : Φ ≠ 0 := by
    rintro rfl
    omega
  have hdvd : Φ ∣ e := by
    rw [← Nat.factorization_prime_le_iff_dvd hΦ0 he0]
    intro p hp
    haveI : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    by_cases hpΦ : p ∣ Φ
    · have hp2 : p ≠ 2 := by
        rintro rfl
        obtain ⟨r, hr⟩ := hΦodd
        omega
      have hpodd : Odd p := hp.odd_of_ne_two hp2
      have hpB : p ∣ q ^ e + 1 := by
        rw [hΦ]
        exact Dvd.dvd.mul_left hpΦ (q + 1)
      have hpA : p ∣ q + 1 := hcon p hp hpB
      have hpq : ¬ p ∣ q := by
        intro h
        first
          | exact hp.not_dvd_one ((Nat.dvd_add_right h).mp hpA)
          | exact hp.not_dvd_one (by simpa using Nat.dvd_sub' hpA h)
      have hq0 : q + 1 ≠ 0 := by omega
      have hlte := padicValNat.pow_add_pow (p := p) (x := q) (y := 1) hpodd hpA hpq he
      rw [one_pow, hΦ, padicValNat.mul hq0 hΦ0] at hlte
      omega
    · rw [padicValNat.eq_zero_of_not_dvd hpΦ]
      exact Nat.zero_le _
  have hle : Φ ≤ e := Nat.le_of_dvd (by omega) hdvd
  have hsize := OMA.E1052ZsigStep.size_lt q hq3 e he3
  have hmul : (q + 1) * Φ ≤ (q + 1) * e := Nat.mul_le_mul le_rfl hle
  omega
