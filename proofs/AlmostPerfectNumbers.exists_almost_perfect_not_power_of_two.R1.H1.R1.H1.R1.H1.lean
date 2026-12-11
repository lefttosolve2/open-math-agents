import OMAReductions.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1
import Mathlib.Tactic

open scoped ArithmeticFunction.sigma

namespace AlmostPerfectR1H1R1H1R1H1Proof

open OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1

private lemma sigma_ge (p k : ℕ) (hp : p.Prime) (hk : 1 ≤ k) : p ^ k + 1 ≤ σ 1 (p ^ k) := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  have hsub : ({0, k} : Finset ℕ) ⊆ Finset.range (k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · simp
    · simp
  calc p ^ k + 1 = ∑ x ∈ ({0, k} : Finset ℕ), p ^ x := by
        rw [Finset.sum_pair (by omega), pow_zero]; ring
    _ ≤ ∑ x ∈ Finset.range (k + 1), p ^ x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

set_option maxHeartbeats 800000 in
private lemma key {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hp5 : 5 ≤ p) (ha2 : 2 ≤ a) (hb2 : 2 ≤ b)
    (hmain : (3:ℤ) * (σ 1 (p ^ a) : ℤ) * (σ 1 (q ^ b) : ℤ)
      = 4 * (p : ℤ) ^ a * (q : ℤ) ^ b - 1) : False := by
  have ha1 : 1 ≤ a := by omega
  have hb1 : 1 ≤ b := by omega
  have hq7 : 7 ≤ q := by
    have h1 := hq.two_le
    have h4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
    have h6 : q ≠ 6 := by rintro rfl; exact absurd hq (by decide)
    omega
  set X : ℤ := (p:ℤ)^a with hX
  set Y : ℤ := (q:ℤ)^b with hY
  set SX : ℤ := (σ 1 (p^a) : ℤ) with hSX
  set SY : ℤ := (σ 1 (q^b) : ℤ) with hSY
  have hmain' : 3 * SX * SY = 4 * X * Y - 1 := hmain
  have hsq : ((q:ℤ) - 1) * SY = (q:ℤ) * Y - 1 := by
    have h := sigma_prime_pow_int (p := q) (k := b) hq
    rw [pow_succ'] at h
    rw [h, ← hY]
  have hsp : ((p:ℤ) - 1) * SX = (p:ℤ) * X - 1 := by
    have h := sigma_prime_pow_int (p := p) (k := a) hp
    rw [pow_succ'] at h
    rw [h, ← hX]
  have hkey0 : Y * (4*X - (4*X - 3*SX) * (q:ℤ)) = 3*SX + 1 - (q:ℤ) := by
    linear_combination (((q:ℤ) - 1)) * hmain' - 3*SX * hsq
  set k : ℤ := 4*X - 3*SX with hkdef
  have hkey : Y * (4*X - k*(q:ℤ)) = 3*SX + 1 - (q:ℤ) := hkey0
  have hXge : 25 ≤ X := by
    rw [hX]
    have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
    have h2 : ((5:ℤ))^2 ≤ ((p:ℤ))^2 := by nlinarith
    have h3 : ((p:ℤ))^2 ≤ ((p:ℤ))^a := pow_le_pow_right₀ (by linarith) ha2
    nlinarith
  have hXpos : 0 < X := by linarith
  have hYge : 49 ≤ Y := by
    rw [hY]
    have hq7' : (7:ℤ) ≤ (q:ℤ) := by exact_mod_cast hq7
    have h2 : ((7:ℤ))^2 ≤ ((q:ℤ))^2 := by nlinarith
    have h3 : ((q:ℤ))^2 ≤ ((q:ℤ))^b := pow_le_pow_right₀ (by linarith) hb2
    nlinarith
  have hYpos : 0 < Y := by linarith
  have hSYge : Y + 1 ≤ SY := by
    rw [hY, hSY]
    have h := sigma_ge q b hq hb1
    have h' : ((q^b + 1 : ℕ) : ℤ) ≤ ((σ 1 (q ^ b) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hSXpos : 0 < SX := by rw [hSX]; positivity
  have hSXhigh : 4 * SX < 5 * X := by
    have hp5' : (5:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp5
    nlinarith [hsp, hSXpos]
  rcases lt_trichotomy k 1 with hk | hk | hk
  · -- k <= 0
    have h1 : SY * k = 4*X*(SY - Y) + 1 := by
      linear_combination SY * hkdef - 1 * hmain'
    have hSYpos : 0 < SY := by linarith
    have hk0 : k ≤ 0 := by linarith
    have hle : SY * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hSYpos) hk0
    have hge : (0:ℤ) < 4*X*(SY - Y) + 1 := by nlinarith [hXpos, hSYge]
    linarith [h1, hle, hge]
  · -- k = 1
    have h3 : 3*SX = 4*X - 1 := by rw [hkdef] at hk; linarith
    have h2 : Y * (4*X - (q:ℤ)) = 4*X - (q:ℤ) := by
      linear_combination hkey + ((q:ℤ)*Y) * hk + h3
    have h4 : (Y - 1) * (4*X - (q:ℤ)) = 0 := by linear_combination h2 - (4*X - (q:ℤ))
    have h5 : (q:ℤ) = 4*X := by
      rcases mul_eq_zero.mp h4 with h | h
      · linarith
      · linarith
    have h6 : (2:ℤ) ∣ (q:ℤ) := ⟨2*X, by rw [h5]; ring⟩
    have h7 : 2 ∣ q := by exact_mod_cast h6
    have h8 : q = 2 := (Nat.Prime.dvd_iff_eq hq (by norm_num)).mp h7
    omega
  · -- k >= 2
    have hk2 : 2 ≤ k := by omega
    set N : ℤ := 3*SX + 1 - (q:ℤ) with hN
    set D : ℤ := 4*X - k*(q:ℤ) with hD
    have hYD : Y * D = N := hkey
    rcases lt_trichotomy N 0 with hNneg | hNzero | hNpos
    · -- N < 0
      have hDneg : D < 0 := by
        have h0 : Y * D < 0 := by rw [hYD]; exact hNneg
        rcases lt_trichotomy D 0 with h | h | h
        · exact h
        · rw [h, mul_zero] at h0
          linarith
        · exact absurd h0 (not_lt.mpr (le_of_lt (mul_pos hYpos h)))
      have e1 : Y * (-D) = -N := by linear_combination (-1:ℤ) * hYD
      have e2 : (-D) - (-N) = (k - 1) * ((q:ℤ) - 1) := by rw [hD, hN]; ring
      have hq7' : (7:ℤ) ≤ (q:ℤ) := by exact_mod_cast hq7
      have e4 : -N < -D := by
        have hk1 : (0:ℤ) < k - 1 := by linarith
        have hq1' : (0:ℤ) < (q:ℤ) - 1 := by linarith
        have hpos : 0 < (k - 1) * ((q:ℤ) - 1) := mul_pos hk1 hq1'
        linarith [e2, hpos]
      have e3 : (0:ℤ) < -N := by linarith
      have hlt : Y * (-D) < -D := by rw [e1]; exact e4
      have hneg : (0:ℤ) < -D := by linarith
      have hY1 : Y < 1 := by nlinarith [hlt, hneg]
      linarith [hYge, hY1]
    · -- N = 0
      have hD0 : D = 0 := by
        rcases mul_eq_zero.mp (by linarith : Y * D = 0) with h | h
        · linarith
        · exact h
      have hq1 : (q:ℤ) = 3*SX + 1 := by linarith
      have h5 : (q:ℤ) = 4*X := by
        have h4 : (4:ℤ)*X = k * (q:ℤ) := by linarith [hD0, hD]
        have h6 : (4:ℤ)*X = (4*X - 3*SX) * (3*SX + 1) := by
          linear_combination h4 + k * hq1 + (3*SX + 1) * hkdef
        have hfac : 3*SX * (4*X - 3*SX - 1) = 0 := by linear_combination (-1:ℤ) * h6
        have h7 : 4*X - 3*SX - 1 = 0 := by
          rcases mul_eq_zero.mp hfac with h | h
          · linarith
          · exact h
        linarith
      have h6 : (2:ℤ) ∣ (q:ℤ) := ⟨2*X, by rw [h5]; ring⟩
      have h7 : 2 ∣ q := by exact_mod_cast h6
      have h8 : q = 2 := (Nat.Prime.dvd_iff_eq hq (by norm_num)).mp h7
      omega
    · -- N > 0
      have hDpos : 0 < D := by
        have h0 : 0 < Y * D := by rw [hYD]; exact hNpos
        rcases lt_trichotomy D 0 with h | h | h
        · exact absurd h0 (not_lt.mpr (le_of_lt (mul_neg_of_pos_of_neg hYpos h)))
        · rw [h, mul_zero] at h0
          exact absurd h0 (lt_irrefl 0)
        · exact h
      have hq15 : q ≤ 15 := by
        by_contra hq
        have hq16 : (16:ℕ) ≤ q := by omega
        nlinarith [hDpos, hSXhigh, hkdef, hXpos, hq16]
      have hYsq : ((q:ℤ))^2 ≤ Y := by
        rw [hY]
        have hq7' : (7:ℤ) ≤ (q:ℤ) := by exact_mod_cast hq7
        exact pow_le_pow_right₀ (by linarith) hb2
      have hND : ((q:ℤ))^2 * D ≤ 3*SX + 1 - (q:ℤ) := by
        have h1 : ((q:ℤ))^2 * D ≤ Y * D := mul_le_mul_of_nonneg_right hYsq (le_of_lt hDpos)
        rw [hYD] at h1
        rw [hN] at h1
        exact h1
      clear hmain' hsq hkey0 hkey hYge hSYge hSXpos hk2 hYsq hDpos hNpos hX hY hSX hSY
      interval_cases q <;> interval_cases p <;> norm_num at * <;> nlinarith [hND, hsp, hkdef, hXpos]

set_option maxHeartbeats 800000 in
private theorem target_proof : ∀ m : ℕ, Odd m → 1 < m → IsSquare m → m.primeFactors.card = 2 →
    ¬ (1 + (2 ^ 2 - 1) * σ 1 m = 2 * (2 ^ 1 * m)) := by
  intro m hodd hm1 hsq hcard heq
  have heqNat : 1 + 3 * σ 1 m = 4 * m := by
    have h3 : (2:ℕ) ^ 2 - 1 = 3 := by decide
    have h4 : 2 * (2 ^ 1 * m) = 4 * m := by ring
    rwa [h3, h4] at heq
  have hm0 : m ≠ 0 := by omega
  have h3m : ¬ 3 ∣ m := by
    rintro ⟨c, rfl⟩
    omega
  have h2m : ¬ 2 ∣ m := by
    rintro ⟨c, hc⟩
    rw [hc] at hodd
    obtain ⟨j, hj⟩ := hodd
    omega
  obtain ⟨p, q, hpq, hfac⟩ := Finset.card_eq_two.mp hcard
  have hpmem : p ∈ m.primeFactors := by rw [hfac]; simp
  have hqmem : q ∈ m.primeFactors := by rw [hfac]; simp
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
  have hpdvd : p ∣ m := Nat.dvd_of_mem_primeFactors hpmem
  have hqdvd : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
  have hp2 : p ≠ 2 := by rintro rfl; exact h2m hpdvd
  have hp3 : p ≠ 3 := by rintro rfl; exact h3m hpdvd
  have hp5 : 5 ≤ p := by
    have h2 := hp.two_le
    have h4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
    omega
  have hsupp : m.factorization.support = {p, q} := by rw [Nat.support_factorization, hfac]
  have hprod : m.factorization.prod (fun x e => x ^ e)
      = p ^ (m.factorization p) * q ^ (m.factorization q) := by
    have h := Finsupp.prod_of_support_subset m.factorization (le_of_eq hsupp)
      (fun x e => x ^ e) (fun i hi => rfl)
    rw [h, Finset.prod_pair hpq]
  have hm_eq : m = p ^ (m.factorization p) * q ^ (m.factorization q) :=
    (Nat.prod_factorization_pow_eq_self hm0).symm.trans hprod
  obtain ⟨k, hk⟩ := hsq
  have hfac2 : m.factorization = 2 • k.factorization := by
    rw [hk, ← pow_two, Nat.factorization_pow]
  have hpeven : Even (m.factorization p) := by
    rw [hfac2, Finsupp.smul_apply, nsmul_eq_mul]
    exact ⟨k.factorization p, by ring⟩
  have hqeven : Even (m.factorization q) := by
    rw [hfac2, Finsupp.smul_apply, nsmul_eq_mul]
    exact ⟨k.factorization q, by ring⟩
  have hppos : 0 < m.factorization p := by
    have h := (Nat.Prime.dvd_iff_one_le_factorization hp hm0).mp hpdvd
    omega
  have hqpos : 0 < m.factorization q := by
    have h := (Nat.Prime.dvd_iff_one_le_factorization hq hm0).mp hqdvd
    omega
  have ha2 : 2 ≤ m.factorization p := by
    obtain ⟨r, hr⟩ := hpeven
    omega
  have hb2 : 2 ≤ m.factorization q := by
    obtain ⟨r, hr⟩ := hqeven
    omega
  have hcop : Nat.Coprime (p ^ m.factorization p) (q ^ m.factorization q) :=
    ((Nat.coprime_primes hp hq).mpr hpq).pow _ _
  have hsig : σ 1 m = σ 1 (p ^ m.factorization p) * σ 1 (q ^ m.factorization q) := by
    conv_lhs => rw [hm_eq]
    exact ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop
  have heqZ : (3:ℤ) * (σ 1 m : ℤ) = 4 * (m:ℤ) - 1 := by
    have h := congrArg (fun n : ℕ => (n:ℤ)) heqNat
    push_cast at h
    linarith
  have hmain : (3:ℤ) * (σ 1 (p ^ m.factorization p) : ℤ)
        * (σ 1 (q ^ m.factorization q) : ℤ)
      = 4 * (p : ℤ) ^ (m.factorization p) * (q : ℤ) ^ (m.factorization q) - 1 := by
    have h1 : (σ 1 m : ℤ) = (σ 1 (p ^ m.factorization p) : ℤ)
        * (σ 1 (q ^ m.factorization q) : ℤ) := by
      conv_lhs => rw [hsig]
      push_cast
      ring
    have h2 : (m:ℤ) = (p:ℤ) ^ (m.factorization p) * (q:ℤ) ^ (m.factorization q) := by
      conv_lhs => rw [hm_eq]
      push_cast
      ring
    rw [h1, h2] at heqZ
    linear_combination heqZ
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · exact key hp hq hlt hp5 ha2 hb2 hmain
  · have hq5 : 5 ≤ q := by
      have h2 := hq.two_le
      have hq2 : q ≠ 2 := by rintro rfl; exact h2m hqdvd
      have hq3 : q ≠ 3 := by rintro rfl; exact h3m hqdvd
      have hq4 : q ≠ 4 := by rintro rfl; exact absurd hq (by decide)
      omega
    have hmain' : (3:ℤ) * (σ 1 (q ^ m.factorization q) : ℤ)
          * (σ 1 (p ^ m.factorization p) : ℤ)
        = 4 * (q : ℤ) ^ (m.factorization q) * (p : ℤ) ^ (m.factorization p) - 1 := by
      linear_combination hmain
    exact key hq hp hgt hq5 hb2 ha2 hmain'

end AlmostPerfectR1H1R1H1R1H1Proof

theorem OMA.solution :
    OMA.R_AlmostPerfectNumbers_exists_almost_perfect_not_power_of_two_R1_H1_R1_H1_R1.H1 :=
  AlmostPerfectR1H1R1H1R1H1Proof.target_proof

