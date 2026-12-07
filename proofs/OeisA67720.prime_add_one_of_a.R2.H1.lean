import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2

-- Step H1 of reduction OeisA67720.prime_add_one_of_a.R2 (reductions/OeisA67720.prime_add_one_of_a.R2.lean)
-- Credit: @julianibarz

/-!
# Semiprime quadratic case (`H1`) of `OeisA67720.prime_add_one_of_a.R2`

We prove that if `k^2 + 1 = p * q` for distinct primes `p < q`,
`φ(k^2 + 1) = k * φ(k + 1)`, and `k ≠ 8`, then `k + 1` is prime.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H1

private lemma prime_factor_totient_bound {p n : ℕ} (hp : p.Prime) (hn : p ∣ n) :
    p * n.totient ≤ (p - 1) * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨m, rfl⟩ := hn
    by_cases hm : m = 0
    · simp [hm]
    by_cases hd : p ∣ m
    · rw [Nat.totient_mul_of_prime_of_dvd hp hd]
      have hlt : m < p * m := lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hm) hp.one_lt
      have h := Nat.mul_le_mul_left p (ih m hlt hd)
      nlinarith
    · rw [Nat.totient_mul_of_prime_of_not_dvd hp hd]
      have h := Nat.mul_le_mul_left (p * (p - 1)) m.totient_le
      nlinarith

private lemma le_cototient_sq {n : ℕ} (hn : 1 < n) (hc : ¬ n.Prime) :
    n ≤ (n - n.totient) ^ 2 := by
  let p := n.minFac
  let m := n / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpdiv : p ∣ n := Nat.minFac_dvd n
  have hm : p * m = n := Nat.mul_div_cancel' hpdiv
  have hpm : p ≤ m := Nat.minFac_le_div (by omega) hc
  have hφ := prime_factor_totient_bound hp hpdiv
  have hsub : p - 1 + 1 = p := by have := hp.pos; omega
  have hnm : n.totient + m ≤ n := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    nlinarith only [hφ, hm, congrArg (fun z : ℕ => z * n) hsub]
  have hcot : m ≤ n - n.totient := by omega
  calc
    n = p * m := hm.symm
    _ ≤ (n - n.totient) * (n - n.totient) := Nat.mul_le_mul (hpm.trans hcot) hcot
    _ = (n - n.totient) ^ 2 := by ring

/-- Vieta jumping bound: if `x^2 + k^2 = k * (d * (x + 1))` with `0 < x < k` and `2 ≤ d`,
then `d^3 ≤ k`. -/
private lemma vieta_defect_bound {x k d : ℕ}
    (hx : 0 < x) (hxk : x < k) (hd : 2 ≤ d)
    (hr : x ^ 2 + k ^ 2 = k * (d * (x + 1))) : d ^ 3 ≤ k := by
  have hdiv : k ∣ x ^ 2 := by
    apply (Nat.dvd_add_iff_left (dvd_pow (dvd_refl k) (by decide : 2 ≠ 0))).mpr
    rw [hr]
    exact dvd_mul_right _ _
  obtain ⟨t, ht⟩ := hdiv
  have htpos : 0 < t := by
    by_contra! hz
    have : t = 0 := by omega
    simp [this] at ht
    omega
  have htk : t < x := by
    by_contra! hf
    nlinarith only [ht, Nat.mul_le_mul_left k hf, Nat.mul_lt_mul_of_pos_right hxk hx]
  have he : k + t = d * (x + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < k)
    nlinarith only [ht, hr]
  have hnext : x ^ 2 + t ^ 2 = d * t * (x + 1) := by
    nlinarith only [ht, congrArg (fun z : ℕ => z * t) he]
  have htd : d ≤ t := by
    by_contra! hsmall
    have hl : d * t < x := by
      by_contra! hl
      nlinarith only [Nat.mul_le_mul_right x hl, hnext,
        Nat.mul_lt_mul_of_pos_right hsmall htpos]
    nlinarith only [Nat.mul_le_mul_right x (show d * t + 1 ≤ x by omega), hnext, hl,
      Nat.zero_le (t * t)]
  have hux : x ≤ d * t := by
    by_contra! hbad
    nlinarith only [Nat.mul_lt_mul_of_pos_right hbad hx, hnext, Nat.mul_le_mul_right t htd]
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le hux
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le htd
  have huv : x * v = t * s := by
    nlinarith only [congrArg (fun z : ℕ => z * x) hv,
      congrArg (fun z : ℕ => z * t) hs, hnext]
  have hvs : v ≤ s := by
    by_contra! hf
    nlinarith only [Nat.mul_lt_mul_of_pos_left hf hx, Nat.mul_le_mul_right s htk.le, huv]
  have hxu : (d - 1) * t + d ≤ x := by
    have hds : d - 1 + 1 = d := by omega
    nlinarith only [hv, hs, hvs, congrArg (fun z : ℕ => z * t) hds]
  obtain ⟨r, hd2⟩ := Nat.exists_eq_add_of_le hd
  rw [hd2] at he hxu hs
  rw [show 2 + r - 1 = 1 + r by omega, hs] at hxu
  rw [hs] at he
  rw [hd2]
  nlinarith only [he, Nat.mul_le_mul_left (2 + r) hxu,
    Nat.zero_le (s * (r * r + 3 * r + 1))]

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H1

theorem OMA.solution : OMA.R_OeisA67720_prime_add_one_of_a_R2.H1 := by
  intro k p q hp hq hpq hprod heq hne
  by_contra hcomp
  have hk3 : 3 ≤ k := by
    by_contra! hlt
    interval_cases k
    · simp at heq
    · exact hcomp (by decide)
    · exact hcomp (by decide)
  have hple : p ≤ k := by
    by_contra! hgt
    have : (k + 1) * (k + 1) ≤ p * q := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  let x := p - 1
  let d := k - (k + 1).totient
  have hxp : x + 1 = p := by dsimp [x]; have := hp.pos; omega
  have hx : 0 < x := by have := hp.one_lt; omega
  have hxk : x < k := by omega
  have hφlt : (k + 1).totient < k + 1 := Nat.totient_lt _ (by omega)
  have hdf : d + (k + 1).totient = k := by dsimp [d]; omega
  have hbd := OMA.R_OeisA67720_prime_add_one_of_a_R2_H1.le_cototient_sq (by omega : 1 < k + 1) hcomp
  have hsmall : k + 1 ≤ (d + 1) ^ 2 := by
    rwa [show k + 1 - (k + 1).totient = d + 1 by omega] at hbd
  have hcalc : x ^ 2 + k ^ 2 = k * (d * (x + 1)) := by
    rw [hprod, Nat.totient_mul ((Nat.coprime_primes hp hq).mpr hpq.ne),
      Nat.totient_prime hp, Nat.totient_prime hq] at heq
    have hqpred : q - 1 + 1 = q := by have := hq.pos; omega
    have hppred : p - 1 + 1 = p := by omega
    have hsum : p + q = k * d + 2 := by
      have hleft : (p - 1) * (q - 1) + p + q = p * q + 1 := by
        nlinarith only [congrArg (fun z : ℕ => z * (q - 1)) hppred,
          congrArg (fun z : ℕ => p * z) hqpred, hppred, hqpred]
      nlinarith only [hleft, hprod, heq, congrArg (fun z : ℕ => k * z) hdf]
    nlinarith only [hprod, congrArg (fun z : ℕ => p * z) hsum,
      congrArg (fun z : ℕ => z * z) hxp, congrArg (fun z : ℕ => (k * d) * z) hxp, hxp]
  by_cases hdd : 2 ≤ d
  · have hc := OMA.R_OeisA67720_prime_add_one_of_a_R2_H1.vieta_defect_bound hx hxk hdd hcalc
    have htwo : d = 2 := by
      by_contra! hno
      obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le (show 3 ≤ d by omega)
      rw [hs] at hc hsmall
      nlinarith only [hc, hsmall, Nat.zero_le (s * (s ^ 2 + 8 * s + 19))]
    rw [htwo] at hc hsmall
    omega
  · interval_cases d <;> norm_num at hsmall
    · omega
    · have hk_eq : k = 3 := by omega
      subst hk_eq
      have : p = 2 ∧ q = 5 := by
        have hp2 := hp.two_le
        have hq2 := hq.two_le
        nlinarith
      rcases this with ⟨rfl, rfl⟩
      norm_num [x] at hcalc
