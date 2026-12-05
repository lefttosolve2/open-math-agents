import OMAReductions.R_oeis_a387405_R1
import Mathlib

namespace QuasiFriendlyExponent

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

private def rep (q t : ℕ) : ℕ := ∑ i ∈ range t, q ^ i

private theorem rep_zero (q : ℕ) : rep q 0 = 0 := by
  simp [rep]

private theorem rep_succ (q t : ℕ) : rep q (t + 1) = rep q t + q ^ t := by
  exact sum_range_succ _ _

private theorem rep_add (q a b : ℕ) : rep q (a + b) = q ^ b * rep q a + rep q b := by
  change (∑ i ∈ range (a + b), q ^ i) =
    q ^ b * (∑ i ∈ range a, q ^ i) + ∑ i ∈ range b, q ^ i
  rw [add_comm a b, sum_range_add, mul_sum, add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  exact pow_add q b i

private theorem rep_mono (q : ℕ) : Monotone (rep q) := by
  apply monotone_nat_of_le_succ
  intro t
  rw [rep_succ]
  exact Nat.le_add_right _ _

private theorem rep_pos (q t : ℕ) (ht : 0 < t) : 0 < rep q t := by
  have hmono := rep_mono q (show 1 ≤ t by omega)
  change 1 ≤ rep q t
  simpa [rep] using hmono

private theorem rep_dvd_rep (q d t : ℕ) (h : d ∣ t) : rep q d ∣ rep q t := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => simp [rep_zero]
  | succ k ih =>
    rw [Nat.mul_succ, rep_add]
    exact dvd_add (dvd_mul_of_dvd_right ih _) (dvd_refl _)

private theorem rep_coprime (q d : ℕ) (hd : 0 < d) : (rep q d).Coprime q := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hd)
  rw [show t.succ = t + 1 by rfl, rep_add, pow_one, show rep q 1 = 1 by simp [rep], add_comm]
  exact (Nat.coprime_add_mul_left_left _ _ _).mpr (Nat.coprime_one_left q)

private theorem rep_not_dvd_succ {q d t : ℕ} (hq : 2 ≤ q) (hd : 2 ≤ d) :
    ¬ rep q d ∣ rep q t + 1 := by
  intro h
  let r := t % d
  have hr : r < d := Nat.mod_lt t (by omega)
  have hsplit : t = d * (t / d) + r := by
    simpa [r, add_comm] using (Nat.mod_add_div t d).symm
  have hdecomp : rep q t + 1 = q ^ r * rep q (d * (t / d)) + (rep q r + 1) := by
    nth_rw 1 [hsplit]
    rw [rep_add, add_assoc]
  have hm : rep q d ∣ q ^ r * rep q (d * (t / d)) :=
    dvd_mul_of_dvd_right (rep_dvd_rep q d _ (dvd_mul_right _ _)) _
  have hrdiv : rep q d ∣ rep q r + 1 := (Nat.dvd_add_iff_right hm).mpr (hdecomp ▸ h)
  have hlt : rep q r + 1 < rep q d := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    rw [show k.succ = k + 1 by rfl, rep_succ]
    have hle : rep q r ≤ rep q k := rep_mono q (show r ≤ k by omega)
    have hp : q ≤ q ^ k := by
      simpa using pow_le_pow_right₀ (show 1 ≤ q by omega) (show 1 ≤ k by omega)
    omega
  exact (not_le_of_gt hlt) (Nat.le_of_dvd (by positivity) hrdiv)

private theorem sigma_lower {m p z : ℕ} (hp : p.Prime) (hm : 0 < m)
    (hmul : m = p * z) : m + z ≤ σ 1 m := by
  have hz : 0 < z := by
    by_contra! h
    have : z = 0 := by omega
    simp [this] at hmul
    omega
  have hzm : z < m := by
    rw [hmul]
    simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hz
  have hzmem : z ∈ m.divisors := Nat.mem_divisors.mpr
    ⟨hmul ▸ dvd_mul_left _ _, hm.ne'⟩
  have hmmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, hm.ne'⟩
  rw [sigma_one_apply, ← sum_pair (f := fun n : ℕ => n) (Nat.ne_of_gt hzm)]
  apply sum_le_sum_of_subset
  intro i hi
  simp only [mem_insert, mem_singleton] at hi
  rcases hi with rfl | rfl
  · exact hmmem
  · exact hzmem

/-- If a prime power `q^b` is quasi-friendly for `q^(b+e) * m` with `e > 0`,
  every divisor greater than one of the total geometric-sum length exceeds `b+1`. -/
theorem no_small_exponent_divisor {q b e m d : ℕ}
    (hq : q.Prime) (he : 0 < e) (hm : 0 < m) (hqm : q.Coprime m)
    (h : σ 1 (q ^ (b + e) * m) * q ^ b =
      (σ 1 (q ^ b) + 1) * (q ^ (b + e) * m))
    (hd : 2 ≤ d) (hdt : d ∣ b + e + 1) : b + 1 < d := by
  by_contra! hdb
  let R := rep q d
  let A := rep q (b + e + 1)
  let D := rep q (b + 1) + 1
  let T := q ^ e
  have hsig : A * (σ 1 m) = T * D * m := by
    have hc := hqm.pow_left (b + e)
    rw [(isMultiplicative_sigma (k := 1)).map_mul_of_coprime hc,
      sigma_one_apply_prime_pow hq, sigma_one_apply_prime_pow hq, pow_add] at h
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hq.pos b)
    convert h using 1
    · rfl
    · dsimp [T, D, rep]
      ring
  have hA : A = T * rep q (b + 1) + rep q e := by
    change rep q (b + e + 1) = q ^ e * rep q (b + 1) + rep q e
    rw [show b + e + 1 = (b + 1) + e by omega, rep_add]
  have hlt : T * D < A + T := by
    have hpos := rep_pos q e he
    dsimp [D]
    rw [hA, Nat.mul_add, Nat.mul_one]
    omega
  have hRm : R.Coprime m := by
    by_contra hn
    obtain ⟨p, hp, hpR, hpm⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    obtain ⟨z, hmul⟩ := hpm
    have hRp : p ≤ R := Nat.le_of_dvd (rep_pos q d (by omega)) hpR
    have hPA : T * p ≤ A := by
      calc
        T * p ≤ T * rep q (b + 1) :=
          Nat.mul_le_mul_left _ (hRp.trans (rep_mono q hdb))
        _ ≤ A := hA ▸ Nat.le_add_right _ _
    have hlow : (A + T) * m ≤ A * (m + z) := by
      calc
        (A + T) * m = A * m + (T * p) * z := by rw [Nat.add_mul, hmul]; ring
        _ ≤ A * m + A * z := Nat.add_le_add_left (Nat.mul_le_mul_right z hPA) _
        _ = A * (m + z) := by ring
    have hupper : A * (m + z) ≤ T * D * m := by
      rw [← hsig]
      exact Nat.mul_le_mul_left _ (sigma_lower hp hm hmul)
    exact (not_lt_of_ge (hlow.trans hupper)) (Nat.mul_lt_mul_of_pos_right hlt hm)
  have hRA : R ∣ A := rep_dvd_rep q d _ hdt
  have hprod : R ∣ T * D * m := hsig ▸ dvd_mul_of_dvd_left hRA _
  have hTD : R ∣ T * D := hRm.dvd_of_dvd_mul_right hprod
  have hRT : R.Coprime T := (rep_coprime q d (by omega)).pow_right e
  exact rep_not_dvd_succ hq.two_le hd (hRT.dvd_of_dvd_mul_left hTD)

end QuasiFriendlyExponent

namespace OMA.R_oeis_a387405_R1_H2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Exclude a prime length for the geometric sum attached to the power of `p`. -/
def H1 : Prop :=
  ∀ p b e m : ℕ, p.Prime → 3 ≤ p → 0 < b → 0 < e → 1 < m → p.Coprime m →
    (∀ q : ℕ, q.Prime → q ∣ m → σ 1 (p ^ b) ≤ q) →
    (b + e + 1).Prime →
    σ 1 (p ^ (b + e) * m) * p ^ b ≠ (σ 1 (p ^ b) + 1) * (p ^ (b + e) * m)

/-- In the composite-length case all prime factors of the length exceed `b + 1`. -/
def H2 : Prop :=
  ∀ p b e m : ℕ, p.Prime → 3 ≤ p → 0 < b → 0 < e → 1 < m → p.Coprime m →
    (∀ q : ℕ, q.Prime → q ∣ m → σ 1 (p ^ b) ≤ q) →
    ¬ (b + e + 1).Prime →
    (b + 2) ^ 2 ≤ b + e + 1 →
    (∀ d : ℕ, 2 ≤ d → d ∣ b + e + 1 → b + 1 < d) →
    σ 1 (p ^ (b + e) * m) * p ^ b ≠ (σ 1 (p ^ b) + 1) * (p ^ (b + e) * m)

theorem main : H1 → H2 → OMA.R_oeis_a387405_R1.H2 := by
  intro hPrime hComposite p b k hp hp3 hb hk hmin hNonPower hForeign h
  let e := k.factorization p
  let m := k / p ^ e
  have hkpos : 0 < k := by omega
  have hpk : p ∣ k := hmin ▸ Nat.minFac_dvd k
  have he : 0 < e := hp.factorization_pos_of_dvd hkpos.ne' hpk
  have hcop : p.Coprime m := Nat.coprime_ordCompl hp hkpos.ne'
  have hme : p ^ e * m = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hm1 : 1 < m := by
    have hm0 : 0 < m := Nat.ordCompl_pos p hkpos.ne'
    by_contra! hn
    have : m = 1 := by omega
    have heq : p ^ e = k := by simpa [this] using hme
    exact hNonPower e heq.symm
  have hForeign' (q : ℕ) (hq : q.Prime) (hqm : q ∣ m) : σ 1 (p ^ b) ≤ q := by
    rw [sigma_one_apply]
    apply hForeign q hq
    · exact hme ▸ dvd_mul_of_dvd_right hqm _
    · rintro rfl
      exact (hp.coprime_iff_not_dvd.mp hcop) hqm
  have hkm : p ^ (b + e) * m = k * p ^ b := by
    rw [pow_add, ← hme]
    ring
  have hEq : σ 1 (p ^ (b + e) * m) * p ^ b =
      (σ 1 (p ^ b) + 1) * (p ^ (b + e) * m) := by
    rw [hkm, sigma_one_apply, sigma_one_apply]
    change OMA.S_oeis_a387405.sg (k * p ^ b) * p ^ b =
      (OMA.S_oeis_a387405.sg (p ^ b) + 1) * (k * p ^ b)
    rw [h]
    ring
  by_cases ht : (b + e + 1).Prime
  · exact hPrime p b e m hp hp3 hb he hm1 hcop hForeign' ht hEq
  have hrough (d : ℕ) (hd : 2 ≤ d) (hdt : d ∣ b + e + 1) : b + 1 < d :=
    QuasiFriendlyExponent.no_small_exponent_divisor hp he (by omega) hcop hEq hd hdt
  have hsmall := hrough (b + e + 1).minFac
    (Nat.minFac_prime (show b + e + 1 ≠ 1 by omega)).two_le
    (Nat.minFac_dvd _)
  have hsq : (b + 2) ^ 2 ≤ b + e + 1 :=
    (Nat.pow_le_pow_left (show b + 2 ≤ (b + e + 1).minFac by omega) 2).trans
      (Nat.minFac_sq_le_self (by omega) ht)
  exact hComposite p b e m hp hp3 hb he hm1 hcop hForeign' ht hsq hrough hEq

end OMA.R_oeis_a387405_R1_H2_R1
