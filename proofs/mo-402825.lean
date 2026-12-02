import OMAStatements.S_mo_402825
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_402825.main := by
  intro a n hn
  let G (b : ℤ) (i : ℕ) : ℤ := ∑ j ∈ range i, b ^ j
  have hprod : ∏ i ∈ Icc 1 n, (a ^ i - 1) = (∏ i ∈ Icc 1 n, G a i) * (a - 1) ^ n := by
    rw [← prod_congr rfl fun i _ => geom_sum_mul a i, prod_mul_distrib, prod_const, Nat.card_Icc,
      show n + 1 - 1 = n by omega]
  rw [hprod, show a ^ (n - 1) * ((∏ i ∈ Icc 1 n, G a i) * (a - 1) ^ n) =
    (a - 1) ^ n * (a ^ (n - 1) * ∏ i ∈ Icc 1 n, G a i) by ring]
  refine mul_dvd_mul_left _ ?_
  by_cases hM0 : a ^ (n - 1) * ∏ i ∈ Icc 1 n, G a i = 0
  · rw [hM0]; exact dvd_zero _
  rw [Int.natCast_dvd, ← Nat.factorization_prime_le_iff_dvd (Nat.factorial_ne_zero n) (Int.natAbs_ne_zero.mpr hM0)]
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  rw [← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hM0), ← Int.natCast_dvd, Nat.cast_pow]
  have hpi : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  by_cases hA : (p : ℤ) ∣ a
  · refine dvd_mul_of_dvd_left ((pow_dvd_pow _ ?_).trans (pow_dvd_pow_of_dvd hA _)) _
    have := padicValNat_factorial_lt_of_ne_zero p (by omega : n ≠ 0); rw [Nat.factorization_def _ hp]; omega
  by_cases hB : (p : ℤ) ∣ a - 1
  · have hGmul (N m : ℕ) : G a (N * m) = G a N * G (a ^ N) m := by
      rcases eq_or_ne a 1 with rfl | h
      · simp [G]
      · refine mul_right_cancel₀ (sub_ne_zero.mpr h) ?_
        have e1 := geom_sum_mul a (N * m); have e2 := geom_sum_mul a N; have e3 := geom_sum_mul (a ^ N) m
        rw [← pow_mul] at e3; linear_combination e1 - e3 - G (a ^ N) m * e2
    have hpk : ∀ k m : ℕ, (p : ℤ) ^ k ∣ G a (p ^ k * m) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro m
        rw [show p ^ (k + 1) * m = (p ^ k * m) * p by ring, hGmul, pow_succ]
        refine mul_dvd_mul (ih m) ?_
        have hb : (p : ℤ) ∣ a ^ (p ^ k * m) - 1 := hB.trans (by simpa using sub_dvd_pow_sub_pow a 1 (p ^ k * m))
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hb ⊢
        simp [G, sub_eq_zero.mp (by simpa using hb : ((a ^ (p ^ k * m) : ℤ) : ZMod p) - 1 = 0)]
    have hvsum : (n.factorial).factorization p = ∑ i ∈ Icc 1 n, i.factorization p := by
      rw [← prod_Ico_id_eq_factorial, Nat.factorization_prod (fun i hi => by simp at hi; omega),
        Finsupp.finsetSum_apply, show Ico 1 (n + 1) = Icc 1 n by ext; simp]
    refine dvd_mul_of_dvd_right ?_ _
    rw [hvsum, ← prod_pow_eq_pow_sum]
    refine prod_dvd_prod_of_dvd _ _ fun i _ => ?_
    have := hpk (i.factorization p) (i / p ^ i.factorization p)
    rwa [Nat.ordProj_mul_ordCompl_eq_self] at this
  · refine dvd_mul_of_dvd_right ?_ _
    have hIcc : Icc 1 n = Ioc 0 n := by ext; simp; omega
    calc (p : ℤ) ^ (n.factorial).factorization p
        ∣ (p : ℤ) ^ (n / (p - 1)) := pow_dvd_pow _ (Nat.factorization_factorial_le_div_pred hp n)
      _ = ∏ _ ∈ (Ioc 0 n).filter ((p - 1) ∣ ·), (p : ℤ) := by rw [prod_const, Nat.Ioc_filter_dvd_card_eq_div]
      _ ∣ ∏ i ∈ (Ioc 0 n).filter ((p - 1) ∣ ·), G a i := prod_dvd_prod_of_dvd _ _ fun i hi => by
          obtain ⟨j, hj⟩ := (mem_filter.mp hi).2
          have hf : (p : ℤ) ∣ a ^ i - 1 := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
            have ha0 : ((a : ℤ) : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
            push_cast; rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one ha0, one_pow, sub_self]
          exact (hpi.dvd_or_dvd (geom_sum_mul a i ▸ hf)).resolve_right hB
      _ ∣ ∏ i ∈ Icc 1 n, G a i := hIcc ▸ prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)
