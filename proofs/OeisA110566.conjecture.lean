import FormalConjectures.OEIS.«110566»
import Mathlib.NumberTheory.Harmonic.Int

/-! 81 never occurs in OEIS A110566 via 3-adic valuations of harmonic numbers. -/

open Nat Finset

private def R (n : ℕ) : ℚ := harmonic n - harmonic (n / 3) / 3

private lemma rem (n : ℕ) : 0 ≤ padicValRat 3 (R n) := by
  induction n with
  | zero => simp [R]
  | succ n ih =>
    unfold R
    by_cases hd : 3 ∣ n + 1
    · rw [show (n + 1) / 3 = n / 3 + 1 by omega, harmonic_succ, harmonic_succ]
      have hn : (n + 1 : ℚ) = 3 * ((n / 3 : ℕ) + 1 : ℚ) := by exact_mod_cast (by omega : n + 1 = 3 * (n / 3 + 1))
      convert ih using 1
      simp [R, Nat.cast_add, hn, mul_inv_rev]
      ring_nf
    · rw [show (n + 1) / 3 = n / 3 by omega, harmonic_succ, add_sub_right_comm]
      by_cases hz : R n + ((n + 1 : ℕ) : ℚ)⁻¹ = 0
      · simp [R] at hz; simp [hz]
      · refine (le_min ih ?_).trans (padicValRat.min_le_padicValRat_add hz)
        rw [padicValRat.inv, padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hd]; simp

private lemma bnd (n : ℕ) (hn : 27 ≤ n) : padicValRat 3 (harmonic n) + log 3 n ≤ 3 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h81 : n < 81
    · interval_cases n <;> decide +kernel
    have prev := ih (n / 3) (by omega) (by omega)
    have : 3 ≤ log 3 (n / 3) := le_log_of_pow_le (by decide) (by omega)
    have q0 := (harmonic_pos (by omega : n / 3 ≠ 0)).ne'
    have hv : padicValRat 3 (harmonic (n / 3) / 3) = padicValRat 3 (harmonic (n / 3)) - 1 := by
      rw [padicValRat.div q0 (by decide), show padicValRat 3 3 = 1 by decide +kernel]
    have he : harmonic n = harmonic (n / 3) / 3 + R n := by unfold R; ring
    have := rem n
    have : padicValRat 3 (harmonic n) = padicValRat 3 (harmonic (n / 3)) - 1 := by
      rw [he]; by_cases hz : R n = 0
      · simpa [hz] using hv
      · rw [padicValRat.add_eq_of_lt (he ▸ (harmonic_pos (by omega)).ne')
          (div_ne_zero q0 (by decide)) hz (by omega), hv]
    have := log_div_base 3 n; omega

theorem OMA.disproof : ¬ (type_of% @OeisA110566.conjecture) := by
  rintro all; obtain ⟨n, _, eq⟩ := all (3 ^ 4) (by decide)
  have hlcm : ∀ m, let L := (Icc 1 m).lcm id
      (harmonic m).den ∣ L ∧ L ≠ 0 ∧ padicValNat 3 L = log 3 m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rcases ih with ⟨hd, hz, hv⟩
      rw [← insert_Icc_right_eq_Icc_add_one (by omega), lcm_insert]
      refine ⟨?_, lcm_ne_zero (succ_ne_zero m) hz, ?_⟩
      · rw [harmonic_succ, _root_.lcm_comm]
        refine (Rat.add_den_dvd_lcm _ _).trans ?_
        rw [Rat.inv_natCast_den_of_pos (succ_pos _)]
        exact lcm_dvd_lcm hd dvd_rfl
      · have hp := prime_three
        change padicValNat 3 (Nat.lcm (m + 1) _) = _
        rw [← factorization_def _ hp, factorization_lcm (by omega) hz, Finsupp.sup_apply,
          factorization_def _ hp, factorization_def _ hp, hv, max_comm]
        exact max_log_padicValNat_succ_eq_log_succ m
  obtain ⟨dvd, _, vL⟩ := hlcm n
  have val := congrArg (padicValNat 3) eq
  rw [OeisA110566.a, padicValNat.div_of_dvd dvd, vL, padicValNat.prime_pow] at val
  by_cases sm : n < 27
  · have := log_mono_right (b := 3) (by omega : n ≤ 26)
    have : log 3 26 = 2 := by decide
    omega
  · have h := bnd n (by omega); rw [padicValRat_def] at h; omega
