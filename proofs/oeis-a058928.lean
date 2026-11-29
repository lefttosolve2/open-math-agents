import OMAStatements.S_oeis_a058928
import Mathlib

namespace OMA.Proof_oeis_a058928

open OMA.S_oeis_a058928

private lemma doubleFactorial_mul_two_pow_factorial (n : ℕ) :
    Nat.doubleFactorial (2 * n - 1) * (2 ^ n * Nat.factorial n) = Nat.factorial (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [h1]
    by_cases hk : k = 0
    · subst hk; decide
    · have h2 : 2 * k - 1 + 2 = 2 * k + 1 := by omega
      have h3 : (2 * k + 1) * Nat.doubleFactorial (2 * k - 1) *
          (2 ^ (k + 1) * Nat.factorial (k + 1)) =
          (2 * k + 2) * (2 * k + 1) *
            (Nat.doubleFactorial (2 * k - 1) * (2 ^ k * Nat.factorial k)) := by
        rw [pow_succ, Nat.factorial_succ]
        ring
      rw [show (2 * k + 1).doubleFactorial = (2 * k + 1) * (2 * k - 1).doubleFactorial by
        conv_lhs => rw [← h2]
        rw [Nat.doubleFactorial_add_two, h2]] at *
      calc (2 * k + 1) * (2 * k - 1).doubleFactorial * (2 ^ (k + 1) * (k + 1).factorial)
          = (2 * k + 2) * (2 * k + 1) * ((2 * k - 1).doubleFactorial * (2 ^ k * k.factorial)) := h3
        _ = (2 * k + 2) * (2 * k + 1) * (2 * k).factorial := by rw [ih]
        _ = (2 * (k + 1)).factorial := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
          ring

private lemma coeffS_eq_ratio (n : ℕ) :
    coeffS n = (A052750 n : ℚ) / (A000165 n : ℚ) := by
  unfold coeffS A034940 A052750 A000165
  have hfac : Nat.factorial (2 * n + 1) =
      (2 * n + 1) * (Nat.doubleFactorial (2 * n - 1) * (2 ^ n * Nat.factorial n)) := by
    rw [Nat.factorial_succ, doubleFactorial_mul_two_pow_factorial]
  have hfac_q : (Nat.factorial (2 * n + 1) : ℚ) =
      (2 * n + 1 : ℚ) * ((Nat.doubleFactorial (2 * n - 1) : ℚ) * ((2 ^ n * Nat.factorial n : ℕ) : ℚ)) := by
    exact_mod_cast hfac
  have hdf_pos : (Nat.doubleFactorial (2 * n - 1) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.doubleFactorial_pos (2 * n - 1))
  have h2n1_pos : (2 * n + 1 : ℚ) ≠ 0 := by positivity
  have hden_pos : ((2 ^ n * Nat.factorial n : ℕ) : ℚ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (Nat.mul_pos (by positivity) (Nat.factorial_pos n))
  rw [hfac_q]
  cases n with
  | zero =>
    norm_num
  | succ k =>
    have hpow : ((2 * (k + 1) + 1 : ℕ) : ℚ) ^ (k + 1) =
        ((2 * (k + 1) + 1 : ℕ) : ℚ) * ((2 * (k + 1) + 1 : ℕ) : ℚ) ^ k := by
      rw [pow_succ']
    simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
      Nat.cast_one] at hpow ⊢
    rw [hpow]
    field_simp [hdf_pos, h2n1_pos, hden_pos]

private lemma d_eq_gcd (n : ℕ) :
    d n = Nat.gcd (Nat.factorial n) (A052750 n) := by
  unfold d
  let g := Nat.gcd (Nat.factorial n) (A052750 n)
  apply le_antisymm
  · refine Finset.sup_le fun k hk => ?_
    have hk1 : k ∣ Nat.factorial n := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hk).1
    have hk2 : k ∣ A052750 n := (Finset.mem_filter.mp hk).2
    have hkg : k ∣ g := Nat.dvd_gcd hk1 hk2
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n)
    exact Nat.le_of_dvd hg_pos hkg
  · have hg_mem : g ∈ (Nat.divisors (Nat.factorial n)).filter (fun k => k ∣ A052750 n) := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,
        Nat.ne_of_gt (Nat.factorial_pos n)⟩, Nat.gcd_dvd_right _ _⟩
    exact Finset.le_sup (f := id) hg_mem

private lemma gcd_A000165_eq_d (n : ℕ) :
    Nat.gcd (A000165 n) (A052750 n) = d n := by
  rw [d_eq_gcd]
  unfold A000165 A052750
  have hodd : Nat.Coprime (2 ^ n) ((2 * n + 1) ^ (n - 1)) :=
    ((Nat.coprime_two_left.mpr (by exact ⟨n, by ring⟩)).pow_left n).pow_right (n - 1)
  exact hodd.gcd_mul_left_cancel (Nat.factorial n)

lemma main_proof : ∀ n : ℕ,
    coeffS n = ((2 * n + 1 : ℚ) ^ ((n : ℤ) - 1)) / ((Nat.factorial n : ℚ) * 2 ^ n) ∧
    coeffS n = (A052750 n : ℚ) / (A000165 n : ℚ) ∧
    (a n : ℚ) = (A000165 n : ℚ) / (d n : ℚ) := by
  intro n
  have hrat := coeffS_eq_ratio n
  refine ⟨?_, hrat, ?_⟩
  · rw [hrat]
    unfold A052750 A000165
    cases n with
    | zero => norm_num
    | succ k =>
      have hexp : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
      rw [hexp, zpow_natCast]
      simp only [Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_one]
      ring
  · unfold a
    rw [hrat]
    have hden_eq : ((A052750 n : ℚ) / (A000165 n : ℚ)).den =
        A000165 n / Nat.gcd (A052750 n) (A000165 n) := by
      have hpos : 0 < A000165 n := by
        unfold A000165
        exact Nat.mul_pos (by positivity) (Nat.factorial_pos n)
      let g := Nat.gcd (A052750 n) (A000165 n)
      have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hpos
      let num' := A052750 n / g
      let den' := A000165 n / g
      have hcop : Nat.Coprime num' den' := Nat.coprime_div_gcd_div_gcd hg_pos
      have hden_pos : 0 < den' :=
        Nat.div_pos (Nat.le_of_dvd hpos (Nat.gcd_dvd_right _ _)) hg_pos
      have hrat_eq : (A052750 n : ℚ) / (A000165 n : ℚ) = (num' : ℚ) / (den' : ℚ) := by
        have hg_ne : (g : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hg_pos)
        have h1 : (A052750 n : ℚ) = (num' : ℚ) * (g : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)).symm
        have h2 : (A000165 n : ℚ) = (den' : ℚ) * (g : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)).symm
        rw [h1, h2, mul_div_mul_right _ _ hg_ne]
      rw [hrat_eq]
      let q : ℚ := (num' : ℚ) / (den' : ℚ)
      have hq_nonneg : 0 ≤ q := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      have hq_num_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq_nonneg
      have hq_eq : (q.num : ℚ) / (q.den : ℚ) = (num' : ℚ) / (den' : ℚ) := Rat.num_div_den q
      have hcross_q : (q.num : ℚ) * (den' : ℚ) = (num' : ℚ) * (q.den : ℚ) := by
        have h1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
        have h2 : (den' : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
        exact (div_eq_div_iff h1 h2).mp hq_eq
      have hcross_z : q.num * (den' : ℤ) = (num' : ℤ) * (q.den : ℤ) := by
        exact_mod_cast hcross_q
      have hcross_n : q.num.natAbs * den' = num' * q.den := by
        have h1 : (q.num.natAbs : ℤ) = q.num := Int.natAbs_of_nonneg hq_num_nn
        exact_mod_cast (by rw [h1]; exact hcross_z :
          (q.num.natAbs : ℤ) * (den' : ℤ) = (num' : ℤ) * (q.den : ℤ))
      have hd1 : q.den ∣ den' := by
        have hcop_q : Nat.Coprime q.den q.num.natAbs := q.reduced.symm
        exact hcop_q.dvd_of_dvd_mul_left ⟨num', by linarith⟩
      have hd2 : den' ∣ q.den := by
        exact hcop.symm.dvd_of_dvd_mul_left ⟨q.num.natAbs, by linarith⟩
      exact Nat.dvd_antisymm hd1 hd2
    rw [hden_eq, Nat.gcd_comm, gcd_A000165_eq_d]
    have hd_dvd : d n ∣ A000165 n := by
      rw [← gcd_A000165_eq_d]; exact Nat.gcd_dvd_left _ _
    have hd_ne : (d n : ℚ) ≠ 0 := by
      rw [d_eq_gcd]
      exact_mod_cast Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.factorial_pos n))
    rw [Nat.cast_div hd_dvd hd_ne]

end OMA.Proof_oeis_a058928

theorem OMA.solution : type_of% @OMA.S_oeis_a058928.main :=
  OMA.Proof_oeis_a058928.main_proof
