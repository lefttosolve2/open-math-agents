import OMAStatements.S_oeis_a220290

/-!
The geometric prime-power sums classify every four-hyperperfect number with
at most two distinct prime factors. To construct exceptions with three or
more primes, remove a single prime factor `q` coprime to the core `u`.
The equation becomes `(5*u - 4*σ(u))*q = 4*σ(u) - 3`.
-/

namespace OMA.R_oeis_a220290_R1

open Nat Finset ArithmeticFunction
open OMA.S_oeis_a220290 (IsFourHyperperfect)

private def sigmaOne (n : ℕ) : ℕ := ArithmeticFunction.sigma 1 n

private theorem balance {n : ℕ} (hn : IsFourHyperperfect n) :
    5 * (n : ℤ) + 3 = 4 * (sigmaOne n : ℤ) := by
  unfold sigmaOne
  linarith only [hn.2]

private theorem geomBalance {p a : ℕ} (hp : p.Prime) :
    ((p : ℤ) - 1) * (sigmaOne (p ^ a) : ℤ) + 1 = (p : ℤ) * (p ^ a : ℕ) := by
  unfold sigmaOne
  rw [sigma_one_apply_prime_pow hp]
  push_cast
  have h := geom_sum_mul_add ((p : ℤ) - 1) (a + 1)
  simp only [sub_add_cancel, _root_.pow_succ'] at h
  simpa only [mul_comm] using h

private theorem geomLower {p a : ℕ} (hp : p.Prime) : p ^ a ≤ sigmaOne (p ^ a) := by
  unfold sigmaOne
  rw [sigma_one_apply_prime_pow hp]
  exact Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _) (by simp)

private theorem powDvd {p a : ℕ} (ha : 0 < a) : p ∣ p ^ a := dvd_pow_self p ha.ne'

private theorem primePowerImpossible {p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (hn : IsFourHyperperfect (p ^ a)) : False := by
  have hb := balance hn
  have hg := geomBalance (a := a) hp
  have h := congrArg (fun z : ℤ => ((p : ℤ) - 1) * z) hb
  change ((p : ℤ) - 1) * (5 * (p ^ a : ℕ) + 3) =
    ((p : ℤ) - 1) * (4 * (sigmaOne (p ^ a) : ℤ)) at h
  have he : ((p : ℤ) - 5) * (p ^ a : ℕ) = -3 * (p : ℤ) - 1 := by linarith only [hg, h]
  have hu : 0 < ((p ^ a : ℕ) : ℤ) := by exact_mod_cast (pow_pos hp.pos a)
  have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hbnd : p < 5 := by
    by_contra! hge
    have hge' : (5 : ℤ) ≤ p := by exact_mod_cast hge
    have hz := mul_nonneg (sub_nonneg.mpr hge') hu.le
    omega
  have hd := powDvd (p := p) ha
  have hlow := hp.two_le
  interval_cases p
  · norm_num at he hd
    omega
  · have h5 : (3 : ℕ) ^ a = 5 := by
      have hi : (((3 : ℕ) ^ a : ℕ) : ℤ) = 5 := by
        change ((3 : ℤ) - 5) * (((3 : ℕ) ^ a : ℕ) : ℤ) = -3 * (3 : ℤ) - 1 at he
        linarith only [he]
      exact_mod_cast hi
    rw [h5] at hd
    norm_num at hd
  · norm_num at hp

private theorem twoPowers {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 0 < a) (hb : 0 < b) (hn : IsFourHyperperfect (p ^ a * q ^ b)) :
    ∃ k : ℕ, 1 ≤ k ∧ p ^ a * q ^ b = (5 ^ k - 4) * 5 ^ (k - 1) := by
  have hc := (Nat.coprime_primes hp hq).mpr hpq.ne
  have hbal := balance hn
  rw [show sigmaOne (p ^ a * q ^ b) = sigmaOne (p ^ a) * sigmaOne (q ^ b) from
    (show (ArithmeticFunction.sigma 1).IsMultiplicative from isMultiplicative_sigma).map_mul_of_coprime
      ((hc.pow_left a).pow_right b)] at hbal
  push_cast at hbal
  let u : ℤ := (p ^ a : ℕ)
  let v : ℤ := (q ^ b : ℕ)
  let s : ℤ := sigmaOne (p ^ a)
  let t : ℤ := sigmaOne (q ^ b)
  change 5 * (u * v) + 3 = 4 * (s * t) at hbal
  have hgp : ((p : ℤ) - 1) * s + 1 = (p : ℤ) * u := geomBalance hp
  have hgq : ((q : ℤ) - 1) * t + 1 = (q : ℤ) * v := geomBalance hq
  have hpu : (p : ℤ) ≤ u := by
    dsimp only [u]
    exact_mod_cast (show p ≤ p ^ a from by simpa using Nat.pow_le_pow_right hp.pos ha)
  have hqv : (q : ℤ) ≤ v := by
    dsimp only [v]
    exact_mod_cast (show q ≤ q ^ b from by simpa using Nat.pow_le_pow_right hq.pos hb)
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast hq.two_le
  have hqgt : (p : ℤ) < q := by exact_mod_cast hpq
  have hs : u ≤ s := by dsimp only [u, s]; exact_mod_cast geomLower (a := a) hp
  have ht : v ≤ t := by dsimp only [v, t]; exact_mod_cast geomLower (a := b) hq
  have hv : 0 < v := by omega
  have hu : 0 < u := by omega
  have ht0 : 0 ≤ t := by omega
  have hple : p ≤ 7 := by
    by_contra! hbig
    have hp9 : (9 : ℤ) ≤ p := by
      have h8 : p ≠ 8 := by rintro rfl; norm_num at hp
      exact_mod_cast (show 9 ≤ p by omega)
    have hq10 : (10 : ℤ) ≤ q := by omega
    have hs8 : 8 * s ≤ 9 * u := by
      have h := mul_nonneg (show 0 ≤ (p : ℤ) - 9 by omega) (sub_nonneg.mpr hs)
      linarith only [h, hgp]
    have ht9 : 9 * t ≤ 10 * v := by
      have h := mul_nonneg (show 0 ≤ (q : ℤ) - 10 by omega) (sub_nonneg.mpr ht)
      linarith only [h, hgq]
    have h1 := mul_le_mul_of_nonneg_right hs8 ht0
    have h2 := mul_le_mul_of_nonneg_left ht9 hu.le
    have h3 := mul_nonneg hu.le hv.le
    linarith only [hbal, h1, h2, h3]
  have hpne2 : p ≠ 2 := by
    rintro rfl
    have he : 2 ∣ 2 ^ a * q ^ b := dvd_mul_of_dvd_left (powDvd ha) _
    obtain ⟨z, hz⟩ := he
    have hz' : ((2 ^ a * q ^ b : ℕ) : ℤ) = 2 * (z : ℤ) := by exact_mod_cast hz
    have heq := hn.2
    omega
  have hcases : p = 3 ∨ p = 5 ∨ p = 7 := by
    interval_cases p <;> first | omega | norm_num at hp
  rcases hcases with rfl | rfl | rfl
  · exfalso
    norm_num at hgp hpu hqgt
    have h1 := mul_le_mul_of_nonneg_left ht (show 0 ≤ s by omega)
    have h2 := mul_le_mul_of_nonneg_right (show 5 * u + 1 ≤ 4 * s by omega) hv.le
    linarith only [hbal, h1, h2, hqv, hqgt]
  · norm_num at hgp hpu hqgt
    have hm : ((q : ℤ) - 1) * (5 * (u * v) + 3) = ((q : ℤ) - 1) * (4 * (s * t)) := by rw [hbal]
    have h₁ := congrArg (fun z : ℤ => 4 * s * z) hgq
    have h₂ := congrArg (fun z : ℤ => (q : ℤ) * v * z) hgp
    have hgap : (5 * u - (q : ℤ)) * (v - 1) = 4 * ((q : ℤ) - 1) := by
      change 4 * s * (((q : ℤ) - 1) * t + 1) = 4 * s * ((q : ℤ) * v) at h₁
      change (q : ℤ) * v * (4 * s + 1) = (q : ℤ) * v * (5 * u) at h₂
      linarith only [hm, h₁, h₂, hgp]
    have hgap_pos : 0 < 5 * u - (q : ℤ) := by
      by_contra! hle
      have hz := mul_nonpos_of_nonpos_of_nonneg hle (show 0 ≤ v - 1 by omega)
      omega
    have hv4 := mul_le_mul_of_nonneg_right (show 1 ≤ 5 * u - (q : ℤ) by omega)
      (show 0 ≤ v - 1 by omega)
    have hb1 : b = 1 := by
      by_contra hne
      have hq2v : (q : ℤ) ^ 2 ≤ v := by
        dsimp only [v]
        exact_mod_cast (Nat.pow_le_pow_right hq.pos (show 2 ≤ b by omega))
      have hqgrowth := mul_nonneg (show 0 ≤ (q : ℤ) - 5 by omega)
        (show 0 ≤ (q : ℤ) + 1 by omega)
      linarith only [hv4, hgap, hq2v, hqgrowth, hqgt]
    subst b
    have hvq : v = q := by simp [v]
    have hmeet : (5 * u - (q : ℤ) - 4) * ((q : ℤ) - 1) = 0 := by
      rw [hvq] at hgap
      linarith only [hgap]
    have hqform : (q : ℤ) = 5 * u - 4 := by
      rcases mul_eq_zero.mp hmeet with hzero | hzero <;> omega
    have hqnat : q = 5 ^ (a + 1) - 4 := by
      have hqform' : (q : ℤ) + 4 = ((5 ^ (a + 1) : ℕ) : ℤ) := by
        dsimp only [u] at hqform
        rw [_root_.pow_succ', Nat.cast_mul]
        push_cast at hqform ⊢
        linarith only [hqform]
      have he : q + 4 = 5 ^ (a + 1) := by exact_mod_cast hqform'
      omega
    exact ⟨a + 1, by omega, by rw [← hqnat]; simp [mul_comm]⟩
  · exfalso
    norm_num at hgp hpu hqgt
    have hqlt : q < 17 := by
      by_contra! hbig
      have h17 : (17 : ℤ) ≤ q := by exact_mod_cast hbig
      have ht16 : 16 * t ≤ 17 * v := by
        have h := mul_nonneg (show 0 ≤ (q : ℤ) - 17 by omega) (sub_nonneg.mpr ht)
        linarith only [h, hgq]
      have h1 := mul_le_mul_of_nonneg_right (show 6 * s ≤ 7 * u by omega) ht0
      have h2 := mul_le_mul_of_nonneg_left ht16 hu.le
      have h3 := mul_nonneg hu.le hv.le
      linarith only [hbal, h1, h2, h3]
    have hqc : q = 11 ∨ q = 13 := by
      interval_cases q <;> first | omega | norm_num at hq
    have hm : ((q : ℤ) - 1) * (5 * (u * v) + 3) = ((q : ℤ) - 1) * (4 * (s * t)) := by rw [hbal]
    have h₁ := congrArg (fun z : ℤ => 12 * s * z) hgq
    change 12 * s * (((q : ℤ) - 1) * t + 1) = 12 * s * ((q : ℤ) * v) at h₁
    have h₂ := congrArg (fun z : ℤ => 2 * (q : ℤ) * v * z) hgp
    change 2 * (q : ℤ) * v * (6 * s + 1) = 2 * (q : ℤ) * v * (7 * u) at h₂
    have hgap : ((15 - (q : ℤ)) * u - 2 * (q : ℤ)) * v = 14 * u + 9 * (q : ℤ) - 11 := by
      linarith only [hm, h₁, h₂, hgp]
    have hue : u = 7 ∨ 49 ≤ u := by
      by_cases hh : a = 1
      · left; simp [u, hh]
      · right
        dsimp only [u]
        exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < (7 : ℕ)) (show 2 ≤ a by omega))
    rcases hqc with rfl | rfl <;> norm_num at hgap hqv
    · rcases hue with hh | hh
      · rw [hh] at hgap
        norm_num at hgap
        have hv31 : (11 : ℕ) ∣ 31 := by
          have hv' : (11 : ℕ) ^ b = 31 := by
            have hv'' : v = 31 := by omega
            dsimp only [v] at hv''
            exact_mod_cast hv''
          exact hv' ▸ powDvd hb
        norm_num at hv31
      · have h := mul_le_mul_of_nonneg_left hqv (show 0 ≤ 4 * u - 22 by omega)
        linarith only [h, hgap, hh]
    · rcases hue with hh | hh
      · rw [hh] at hgap
        norm_num at hgap
        omega
      · have h := mul_le_mul_of_nonneg_left hqv (show 0 ≤ 2 * u - 26 by omega)
        linarith only [h, hgap, hh]

/-- Every solution outside the recorded family has at least three distinct prime factors. -/
theorem support_lower_bound {n : ℕ} (hn : IsFourHyperperfect n)
    (hex : ∀ k : ℕ, 1 ≤ k → n ≠ (5 ^ k - 4) * 5 ^ (k - 1)) :
    3 ≤ n.primeFactors.card := by
  classical
  by_contra! hh
  have hn0 := hn.1.ne'
  have he := Nat.prod_primeFactors_pow_factorization hn0
  have hcase : n.primeFactors.card = 0 ∨ n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 := by omega
  rcases hcase with h | h | h
  · rw [Finset.card_eq_zero.mp h] at he
    simp at he
    subst n
    norm_num [IsFourHyperperfect] at hn
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h
    have hpm : p ∈ n.primeFactors := by simp [hp]
    rw [hp, Finset.prod_singleton] at he
    exact primePowerImpossible (Nat.prime_of_mem_primeFactors hpm)
      ((Nat.prime_of_mem_primeFactors hpm).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm))
      (he ▸ hn)
  · obtain ⟨p, q, hpq, hpqset⟩ := Finset.card_eq_two.mp h
    have hpm : p ∈ n.primeFactors := by simp [hpqset]
    have hqm : q ∈ n.primeFactors := by simp [hpqset]
    rw [hpqset, Finset.prod_pair hpq] at he
    have hp := Nat.prime_of_mem_primeFactors hpm
    have hq := Nat.prime_of_mem_primeFactors hqm
    have ha := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hpm)
    have hb := hq.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqm)
    rcases (lt_or_gt_of_ne hpq) with hlt | hlt
    · obtain ⟨k, hk, hform⟩ := twoPowers hp hq hlt ha hb (he ▸ hn)
      exact hex k hk (he.trans hform)
    · rw [mul_comm] at he
      obtain ⟨k, hk, hform⟩ := twoPowers hq hp hlt hb ha (he ▸ hn)
      exact hex k hk (he.trans hform)

private def admissible (u q : ℕ) : Prop :=
  0 < u ∧ 2 ≤ u.primeFactors.card ∧ 2 ≤ q ∧ Nat.Coprime u q ∧
  0 < 5 * (u : ℤ) - 4 * (sigmaOne u : ℤ) ∧
  (5 * (u : ℤ) - 4 * (sigmaOne u : ℤ)) * q = 4 * (sigmaOne u : ℤ) - 3

/-- The exact linear quotient admits unbounded cores with any prescribed finite primality sieve. -/
def H1 : Prop := ∀ B D : ℕ, ∃ u q : ℕ, B < u ∧ admissible u q ∧
  ∀ d : ℕ, 2 ≤ d → d < q → d ≤ D → ¬ d ∣ q

/-- For this constrained quotient, a fixed finite sieve already guarantees primality. -/
def H2 : Prop := ∃ D : ℕ, ∀ u q : ℕ, admissible u q →
  (∀ d : ℕ, 2 ≤ d → d < q → d ≤ D → ¬ d ∣ q) → q.Prime

private theorem known_support {k : ℕ} {r : ℕ}
    (hr : r.Prime) (he : r = 5 ^ k - 4) :
    ((5 ^ k - 4) * 5 ^ (k - 1)).primeFactors.card ≤ 2 := by
  rw [← he]
  by_cases h : k - 1 = 0
  · simp [h, hr.primeFactors]
  · rw [Nat.primeFactors_mul hr.ne_zero (by positivity), hr.primeFactors,
      Nat.primeFactors_prime_pow h (by decide : Nat.Prime 5)]
    exact (Finset.card_union_le _ _).trans (by simp)

private theorem prime_of_sigma_eq {r : ℕ} (hr : 2 ≤ r) (hs : sigmaOne r = r + 1) : r.Prime := by
  refine Nat.prime_def_lt.mpr ⟨hr, ?_⟩
  intro d hdr hd
  by_contra hne
  have hdne : d ≠ r := hdr.ne
  let S : Finset ℕ := {1, d, r}
  have hsub : S ⊆ r.divisors := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨hd, by omega⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hsub (fun _ _ _ => Nat.zero_le _)
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hs' : (∑ x ∈ S, x) = 1 + (d + r) := by
    simp [S, Ne.symm hne, hdne, show (1 : ℕ) ≠ r by omega]
  change (∑ x ∈ S, x) ≤ ∑ x ∈ r.divisors, x at hle
  rw [hs', ← sigma_one_apply, ← show sigmaOne r = ArithmeticFunction.sigma 1 r from rfl, hs] at hle
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220290.main := by
  intro h₁ h₂
  obtain ⟨D, hD⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨u, q, huB, hadm, hsieve⟩ := h₁ B D
  have hqp := hD u q hadm hsieve
  obtain ⟨hu, hcard, hq, hc, _, he⟩ := hadm
  have hmul : IsFourHyperperfect (u * q) := by
    refine ⟨Nat.mul_pos hu hqp.pos, ?_⟩
    change ((u * q : ℕ) : ℤ) = 4 * ((sigmaOne (u * q) : ℤ) - (u * q : ℕ) - 1) + 1
    rw [show sigmaOne (u * q) = sigmaOne u * sigmaOne q from
      (show (ArithmeticFunction.sigma 1).IsMultiplicative from isMultiplicative_sigma).map_mul_of_coprime hc]
    have hsq : sigmaOne q = q + 1 := by
      simpa [sigmaOne, Finset.sum_range_succ, add_comm] using (sigma_one_apply_prime_pow (i := 1) hqp)
    rw [hsq]
    push_cast
    linarith only [he]
  have ht : 3 ≤ (u * q).primeFactors.card := by
    rw [Nat.primeFactors_mul hu.ne' hqp.ne_zero, hqp.primeFactors, Finset.union_singleton]
    have hnot : q ∉ u.primeFactors := by
      intro hmem
      exact (hqp.coprime_iff_not_dvd.mp hc.symm) (Nat.dvd_of_mem_primeFactors hmem)
    rw [Finset.card_insert_of_notMem hnot]
    omega
  refine ⟨u * q, ⟨hmul, ?_⟩, huB.trans_le (Nat.le_mul_of_pos_right _ hqp.pos)⟩
  intro k hk hkform
  have hk₂ : 2 ≤ k := by
    by_contra! hsmall
    have hh : k = 1 := by omega
    subst k
    norm_num at hkform
    exact hqp.ne_one hkform.2
  let r : ℕ := 5 ^ k - 4
  let v : ℕ := 5 ^ (k - 1)
  have hre : (5 : ℕ) ^ k = 5 * v := by
    dsimp only [v]
    conv_lhs => rw [show k = (k - 1) + 1 by omega, _root_.pow_succ']
  have hv5 : 5 ≤ v := by
    dsimp only [v]
    simpa using Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) (show 1 ≤ k - 1 by omega)
  have hr : 2 ≤ r := by dsimp only [r]; omega
  have hf : ¬ 5 ∣ r := by
    dsimp only [r]
    rw [hre, Nat.dvd_iff_mod_eq_zero]
    omega
  have hcop : Nat.Coprime r v :=
    ((Nat.prime_five.coprime_iff_not_dvd.mpr hf).symm).pow_right _
  have hbal := balance hmul
  change u * q = r * v at hkform
  rw [hkform, show sigmaOne (r * v) = sigmaOne r * sigmaOne v from
    (show (ArithmeticFunction.sigma 1).IsMultiplicative from isMultiplicative_sigma).map_mul_of_coprime hcop] at hbal
  push_cast at hbal
  have hg : 4 * (sigmaOne v : ℤ) + 1 = 5 * (v : ℤ) := by
    exact geomBalance (a := k - 1) Nat.prime_five
  have hrz : (r : ℤ) + 4 = 5 * (v : ℤ) := by
    exact_mod_cast (show r + 4 = 5 * v by dsimp only [r]; omega)
  have h1 := congrArg (fun z : ℤ => (sigmaOne r : ℤ) * z) hg
  change (sigmaOne r : ℤ) * (4 * (sigmaOne v : ℤ) + 1) =
    (sigmaOne r : ℤ) * (5 * (v : ℤ)) at h1
  have h2 := congrArg (fun z : ℤ => ((r : ℤ) + 1) * z) hrz
  change ((r : ℤ) + 1) * ((r : ℤ) + 4) = ((r : ℤ) + 1) * (5 * (v : ℤ)) at h2
  have h3 := congrArg (fun z : ℤ => (sigmaOne r : ℤ) * z) hrz
  change (sigmaOne r : ℤ) * ((r : ℤ) + 4) = (sigmaOne r : ℤ) * (5 * (v : ℤ)) at h3
  have hs : (sigmaOne r : ℤ) * ((r : ℤ) + 3) = ((r : ℤ) + 1) * ((r : ℤ) + 3) := by
    linarith only [hbal, h1, h2, h3, hrz]
  have hsig : sigmaOne r = r + 1 := by
    exact_mod_cast (mul_right_cancel₀ (show (r : ℤ) + 3 ≠ 0 by positivity) hs)
  have hc' := known_support (prime_of_sigma_eq hr hsig) (rfl : r = 5 ^ k - 4)
  rw [hkform] at ht
  change (r * v).primeFactors.card ≤ 2 at hc'
  omega

end OMA.R_oeis_a220290_R1
