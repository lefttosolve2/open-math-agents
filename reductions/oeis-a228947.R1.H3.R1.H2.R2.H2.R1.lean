import OMAReductions.R_oeis_a228947_R1_H3_R1_H2_R2

/-!
The Euler-product window for σ(n) = n + φ(n) excludes all six-prime
odd square roots that are coprime to 15. If the support is the first six
primes above 5, the finite-geometric correction is too large. If any
prime is replaced, the totient density is already too large.
-/

namespace OMA.R_oeis_a228947_R1_H3_R1_H2_R2_H2_R1

open Finset ArithmeticFunction
open scoped BigOperators

private def euler (p : ℕ) : ℚ := 1 - (p : ℚ)⁻¹

private def correction (p e : ℕ) : ℚ := 1 - 1 / (p : ℚ) ^ (e + 1)

private def density (S : Finset ℕ) : ℚ := ∏ p ∈ S, euler p

private theorem euler_mono {p q : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q) : euler p ≤ euler q := by
  have hp' : (0 : ℚ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  simpa only [euler, one_div] using sub_le_sub_left (one_div_le_one_div_of_le hp' hq') 1

private theorem euler_nonneg {p : ℕ} (hp : 1 ≤ p) : 0 ≤ euler p := by
  have h := euler_mono (by decide : 1 ≤ 1) hp
  simpa only [euler, Nat.cast_one, inv_one, sub_self] using h

private theorem geom_euler (p e : ℕ) (hp : p.Prime) :
    (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * euler p = (p : ℚ) ^ e * correction p e := by
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hg := geom_sum_mul_add ((p : ℚ) - 1) (e + 1)
  rw [sub_add_cancel] at hg
  have hsub : (∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1) =
      (p : ℚ) ^ (e + 1) - 1 := by linarith only [hg]
  calc
    _ = ((∑ i ∈ range (e + 1), (p : ℚ) ^ i) * ((p : ℚ) - 1)) / p := by
      unfold euler
      field_simp
    _ = (p : ℚ) ^ e * correction p e := by
      rw [hsub]
      unfold correction
      rw [pow_succ]
      field_simp

private theorem sigma_euler {n : ℕ} (hn : n ≠ 0) :
    (sigma 1 n : ℚ) * density n.primeFactors =
      (n : ℚ) * ∏ p ∈ n.primeFactors, correction p (n.factorization p) := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn, Nat.cast_prod]
  simp only [Nat.mul_one, Nat.cast_sum, Nat.cast_pow, density, ← prod_mul_distrib]
  calc
    _ = ∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p * correction p (n.factorization p) :=
      prod_congr rfl fun p hp => geom_euler p _ (Nat.prime_of_mem_primeFactors hp)
    _ = _ := by
      rw [prod_mul_distrib]
      congr 1
      simpa only [Nat.cast_prod, Nat.cast_pow] using
        congrArg (fun j : ℕ => (j : ℚ)) (Nat.prod_primeFactors_pow_factorization hn).symm

private theorem balance {m : ℕ} (hm : m ≠ 0)
    (heq : sigma 1 (m ^ 2) = m ^ 2 + Nat.totient (m ^ 2)) :
    (1 + density m.primeFactors) * density m.primeFactors =
      ∏ p ∈ m.primeFactors, correction p (2 * m.factorization p) := by
  have h := sigma_euler (pow_ne_zero 2 hm)
  rw [heq, Nat.cast_add, Nat.totient_eq_mul_prod_factors,
    Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)] at h
  simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h
  have hm' : ((m ^ 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hm
  apply mul_left_cancel₀ hm'
  calc
    _ = (((m ^ 2 : ℕ) : ℚ) + ((m ^ 2 : ℕ) : ℚ) * density m.primeFactors) *
        density m.primeFactors := by ring
    _ = _ := h

private theorem correction_bounds {p e : ℕ} (hp : 2 ≤ p) (he : 2 ≤ e) :
    0 ≤ correction p 2 ∧ correction p 2 ≤ correction p e ∧ correction p e ≤ 1 := by
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hpow : (p : ℚ) ^ 3 ≤ (p : ℚ) ^ (e + 1) :=
    pow_le_pow_right₀ (by linarith) (by omega)
  have hpos : (0 : ℚ) < (p : ℚ) ^ 3 := pow_pos (by linarith) _
  have hlow : (1 : ℚ) ≤ (p : ℚ) ^ 3 := one_le_pow₀ (by linarith)
  refine ⟨?_, sub_le_sub_left (one_div_le_one_div_of_le hpos hpow) _, ?_⟩
  · exact sub_nonneg.mpr ((div_le_one hpos).mpr hlow)
  · exact sub_le_self _ (by positivity)

private def firstFive : Finset ℕ := {7, 11, 13, 17, 19}
private def firstSix : Finset ℕ := insert 23 firstFive

private theorem firstFive_card : firstFive.card = 5 := by decide +kernel
private theorem firstSix_card : firstSix.card = 6 := by decide +kernel

private theorem prime_in_five {p : ℕ} (hp : p.Prime) (hl : 7 ≤ p) (hh : p ≤ 19) :
    p ∈ firstFive := by
  interval_cases p <;> first | decide | norm_num at hp

private theorem prime_in_six {p : ℕ} (hp : p.Prime) (hl : 7 ≤ p) (hh : p < 29) :
    p ∈ firstSix := by
  interval_cases p <;> first | decide | norm_num at hp

private theorem firstFive_min (S : Finset ℕ) (hcard : S.card = 5)
    (hS : ∀ p ∈ S, p.Prime ∧ 7 ≤ p) : density firstFive ≤ density S := by
  have hlo : euler 19 ^ (S \ firstFive).card ≤ ∏ p ∈ S \ firstFive, euler p := by
    rw [← prod_const]
    refine prod_le_prod (fun _ _ => euler_nonneg (by decide)) fun p hp => ?_
    obtain ⟨hps, hp5⟩ := mem_sdiff.mp hp
    have hp' := hS p hps
    have h19 : 19 ≤ p := by
      by_contra! h
      exact hp5 (prime_in_five hp'.1 hp'.2 h.le)
    exact euler_mono (by decide) h19
  have hhi : (∏ p ∈ firstFive \ S, euler p) ≤ euler 19 ^ (firstFive \ S).card := by
    rw [← prod_const]
    have bounds : ∀ p ∈ firstFive, 1 ≤ p ∧ p ≤ 19 := by decide +kernel
    exact prod_le_prod (fun p hp => euler_nonneg (bounds p (mem_sdiff.mp hp).1).1)
      (fun p hp => euler_mono (bounds p (mem_sdiff.mp hp).1).1 (bounds p (mem_sdiff.mp hp).1).2)
  have hu : euler 19 ≤ 1 := by decide +kernel
  have hc' : (S \ firstFive).card ≤ (firstFive \ S).card :=
    card_sdiff_le_card_sdiff_iff.mpr (by rw [hcard, firstFive_card])
  have hpow := pow_le_pow_of_le_one (euler_nonneg (show 1 ≤ 19 by decide)) hu hc'
  have hdiff := hhi.trans (hpow.trans hlo)
  have hI : 0 ≤ ∏ p ∈ S ∩ firstFive, euler p :=
    prod_nonneg fun p hp => euler_nonneg (hS p (mem_inter.mp hp).1).1.one_le
  have hleft : (∏ p ∈ firstFive \ S, euler p) * (∏ p ∈ S ∩ firstFive, euler p) = density firstFive := by
    simpa only [sdiff_inter_self_right, density] using
      (prod_sdiff (f := euler) (inter_subset_right : S ∩ firstFive ⊆ firstFive))
  have hright : (∏ p ∈ S \ firstFive, euler p) * (∏ p ∈ S ∩ firstFive, euler p) = density S := by
    simpa only [sdiff_inter_self_left, density] using
      (prod_sdiff (f := euler) (inter_subset_left : S ∩ firstFive ⊆ S))
  rw [← hleft, ← hright]
  exact mul_le_mul_of_nonneg_right hdiff hI

private theorem six_without_five {m : ℕ} (ho : Odd m) (h3 : ¬ 3 ∣ m)
    (h5 : ¬ 5 ∣ m) (hc : m.primeFactors.card = 6) :
    sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2) := by
  intro heq
  let S := m.primeFactors
  have hm := ho.pos.ne'
  have hS (p : ℕ) (hp : p ∈ S) : p.Prime ∧ 7 ≤ p := by
    have hpri := Nat.prime_of_mem_primeFactors hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have h2' : p ≠ 2 := fun h => (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr (h ▸ hd))
    have h3' : p ≠ 3 := fun h => h3 (h ▸ hd)
    have h5' : p ≠ 5 := fun h => h5 (h ▸ hd)
    have hodd := Nat.odd_iff.mp (hpri.odd_of_ne_two h2')
    exact ⟨hpri, by have := hpri.two_le; omega⟩
  have hbal := balance hm heq
  change (1 + density S) * density S = ∏ p ∈ S, correction p (2 * m.factorization p) at hbal
  have bounds (p : ℕ) (hp : p ∈ S) :=
    correction_bounds (hS p hp).1.two_le
      (show 2 ≤ 2 * m.factorization p by
        have := (hS p hp).1.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)
        omega)
  by_cases he : S = firstSix
  · have hlow : (∏ p ∈ S, correction p 2) ≤ (1 + density S) * density S := by
      rw [hbal]
      exact prod_le_prod (fun p hp => (bounds p hp).1) (fun p hp => (bounds p hp).2.1)
    rw [he] at hlow
    exact (not_le_of_gt (show (1 + density firstSix) * density firstSix <
      ∏ p ∈ firstSix, correction p 2 by decide +kernel)) hlow
  · have hnot : ¬ S ⊆ firstSix := by
      intro hsub
      exact he (eq_of_subset_of_card_le hsub (by rw [firstSix_card, hc]))
    obtain ⟨q, hq, hqSix⟩ := not_subset.mp hnot
    have hq29 : 29 ≤ q := by
      by_contra! hh
      exact hqSix (prime_in_six (hS q hq).1 (hS q hq).2 hh)
    have hE : (S.erase q).card = 5 := by rw [card_erase_of_mem hq, hc]
    have hE' := firstFive_min (S.erase q) hE (fun p hp => hS p (mem_of_mem_erase hp))
    have hlarge : euler 29 * density firstFive ≤ density S := by
      calc
        _ ≤ euler q * density (S.erase q) :=
          mul_le_mul (euler_mono (by decide) hq29) hE'
            (show 0 ≤ density firstFive by decide +kernel)
            (euler_nonneg (hS q hq).1.one_le)
        _ = _ := by exact mul_prod_erase _ _ hq
    have hlarge' : (829440 / 1339481 : ℚ) ≤ density S :=
      (show (829440 / 1339481 : ℚ) = euler 29 * density firstFive by decide +kernel).le.trans hlarge
    have hupper : (1 + density S) * density S ≤ 1 := by
      rw [hbal, ← prod_const_one (s := S)]
      refine prod_le_prod (fun p hp => (bounds p hp).1.trans (bounds p hp).2.1) ?_
      exact fun p hp => (bounds p hp).2.2
    have hupper' := mul_le_mul (show 1 + (829440 / 1339481 : ℚ) ≤ 1 + density S by linarith)
      hlarge' (by norm_num) (by linarith : 0 ≤ 1 + density S)
    exact (not_le_of_gt (show 1 < (1 + (829440 / 1339481 : ℚ)) * (829440 / 1339481 : ℚ) by norm_num))
      (hupper'.trans hupper)

def H1 : Prop := ∀ m : ℕ, Odd m → m.primeFactors.card = 6 → ¬ 3 ∣ m → 5 ∣ m →
  (∃ p ∈ m.primeFactors, p % 3 = 1) → sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m : ℕ, Odd m → 7 ≤ m.primeFactors.card → ¬ 3 ∣ m →
  (∃ p ∈ m.primeFactors, p % 3 = 1) → sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1_H2_R2.H2 := by
  intro h₁ h₂ m ho hc h3 hmod
  by_cases h : m.primeFactors.card = 6
  · by_cases h5 : 5 ∣ m
    · exact h₁ m ho h h3 h5 hmod
    · exact six_without_five ho h3 h5 h
  · exact h₂ m ho (by omega) h3 hmod

end OMA.R_oeis_a228947_R1_H3_R1_H2_R2_H2_R1
