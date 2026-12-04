import OMAReductions.R_oeis_a400171_R2
import Mathlib.NumberTheory.Bertrand

namespace OMA.P_oeis_a400171_R2_H1
open OMA.S_oeis_a400171

private lemma prod_subset_primorial (m : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ m) :
    (∏ p ∈ S, p) ≤ primorial m := by
  unfold primorial
  have hsub : S ⊆ (Finset.range (m + 1)).filter Nat.Prime := by
    intro p hp
    have ⟨hpr, hle⟩ := hS p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hpr⟩
  exact Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (Finset.mem_filter.1 hp).2.one_le)

private lemma dvd_primorial_of_prime {p m : ℕ} (hp : p.Prime) (hle : p ≤ m) :
    p ∣ primorial m := by
  unfold primorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hp⟩)

private lemma primorial_pos (m : ℕ) : 0 < primorial m := by
  unfold primorial
  exact Finset.prod_pos (fun p hp => (Finset.mem_filter.1 hp).2.pos)

private lemma primorial_gt_two_mul {q : ℕ} (hq : q.Prime) (hq7 : 7 ≤ q) :
    2 * q < primorial (q - 1) := by
  by_cases hq13 : 13 ≤ q
  · obtain ⟨r, hrp, hr1, hr2⟩ := Nat.exists_prime_lt_and_le_two_mul ((q - 1) / 2) (by omega)
    have hr_gt3 : 3 < r := by omega
    have hr_le : r ≤ q - 1 := by omega
    have hprod := prod_subset_primorial (q - 1) {2, 3, r} (by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨by decide, by omega⟩
      · exact ⟨by decide, by omega⟩
      · exact ⟨hrp, hr_le⟩)
    rw [Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)] at hprod
    omega
  · have hq_cases : q = 7 ∨ q = 11 := by
      have : q = 7 ∨ q = 8 ∨ q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact absurd hq (by decide)
      · exact Or.inr rfl
      · exact absurd hq (by decide)
    rcases hq_cases with rfl | rfl
    · decide +kernel
    · decide +kernel

private lemma primorial_gt_three_sq {r : ℕ} (hr : r.Prime) (hr29 : 29 ≤ r) :
    3 * r ^ 2 < primorial (r - 1) := by
  obtain ⟨r₁, hr1p, hr1_lo, hr1_hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((r - 1) / 2) (by omega)
  obtain ⟨r₂, hr2p, hr2_lo, hr2_hi⟩ := Nat.exists_prime_lt_and_le_two_mul ((r₁ - 1) / 2) (by omega)
  have h1 : 7 < r₂ := by omega
  have h2 : r₂ < r₁ := by omega
  have h3 : r₁ ≤ r - 1 := by omega
  have hprod := prod_subset_primorial (r - 1) {2, 3, 5, 7, r₂, r₁} (by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨by decide, by omega⟩
    · exact ⟨by decide, by omega⟩
    · exact ⟨by decide, by omega⟩
    · exact ⟨by decide, by omega⟩
    · exact ⟨hr2p, by omega⟩
    · exact ⟨hr1p, h3⟩)
  rw [Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_insert (by simp; omega), Finset.prod_insert (by simp; omega),
      Finset.prod_pair (by omega)] at hprod
  have h2r1 : r ≤ 2 * r₁ := by omega
  have h4r2 : r ≤ 4 * r₂ := by omega
  have hmul : r ^ 2 ≤ 8 * (r₂ * r₁) := by nlinarith
  nlinarith

private lemma case_prime_pow {k : ℕ} (hk : 1 < k)
    (hcap : ∀ p : ℕ, p.Prime → ¬ p ^ p ∣ k)
    (hdvd : primorialLog k ∣ arithmeticDerivative k)
    (hpp : IsPrimePow k) :
    k ∈ ({2, 10, 15} : Finset ℕ) ∧ arithmeticDerivative k / primorialLog k = 1 ∧ Squarefree k := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, e, hp, he, rfl⟩ := hpp
  have hpf : (p ^ e).primeFactors = {p} := Nat.primeFactors_prime_pow he.ne' hp
  have hfac : (p ^ e).factorization p = e := by
    rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same]
  have hdiv : p ^ e / p = p ^ (e - 1) := by
    have heq : p ^ e = p ^ (e - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel he]
    rw [heq, Nat.mul_div_cancel _ hp.pos]
  have hD : arithmeticDerivative (p ^ e) = e * p ^ (e - 1) := by
    unfold arithmeticDerivative
    rw [hpf, Finset.sum_singleton, hfac, hdiv]
  have hL : primorialLog (p ^ e) = e * primorial (p - 1) := by
    unfold primorialLog
    rw [hpf, Finset.sum_singleton, hfac]
  rw [hD, hL] at hdvd
  have hpdvd : primorial (p - 1) ∣ p ^ (e - 1) := (mul_dvd_mul_iff_left he.ne').1 hdvd
  have hp2 : p = 2 := by
    by_contra hne
    have hge3 : 3 ≤ p := by have := hp.two_le; omega
    have h2dvd : 2 ∣ p ^ (e - 1) :=
      (dvd_primorial_of_prime (by decide : Nat.Prime 2) (by omega)).trans hpdvd
    have h2p : 2 ∣ p := Nat.Prime.dvd_of_dvd_pow (by decide : Nat.Prime 2) h2dvd
    rcases (Nat.dvd_prime hp).1 h2p with h1 | h2
    · omega
    · exact hne h2.symm
  subst hp2
  have he1 : e = 1 := by
    by_contra hne
    have hge2 : 2 ≤ e := by omega
    apply hcap 2 (by decide)
    exact pow_dvd_pow 2 hge2
  subst he1
  simp only [pow_one]
  refine ⟨by decide, ?_, (by decide : Nat.Prime 2).squarefree⟩
  rw [show arithmeticDerivative 2 = 1 by decide +kernel, show primorialLog 2 = 1 by decide +kernel]

private lemma sf_factorization_one {k p : ℕ} (hsf : Squarefree k) (hp : p ∈ k.primeFactors) :
    k.factorization p = 1 := by
  have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hdvd : p ∣ k := Nat.dvd_of_mem_primeFactors hp
  have hk0 : k ≠ 0 := hsf.ne_zero
  have hpos : 1 ≤ k.factorization p := Nat.Prime.factorization_pos_of_dvd hpr hk0 hdvd
  have hle : k.factorization p ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ k.factorization p := by omega
    have hp2 : p ^ 2 ∣ k := (Nat.Prime.pow_dvd_iff_le_factorization hpr hk0).2 h2
    have hunit : IsUnit p := hsf p (by simpa [sq] using hp2)
    rw [Nat.isUnit_iff] at hunit
    exact hpr.ne_one hunit
  omega

private lemma sf_card2_check : ∀ p q : Fin 6, p.val.Prime → q.val.Prime → p.val < q.val →
    (primorial (p.val - 1) + primorial (q.val - 1) ∣ q.val + p.val) →
    p.val * q.val = 10 ∨ p.val * q.val = 15 := by
  decide +kernel

private lemma sf_card3_small : ∀ p q r : Fin 29,
    p.val.Prime → q.val.Prime → r.val.Prime → p.val < q.val → q.val < r.val →
    ¬ (primorial (p.val - 1) + primorial (q.val - 1) + primorial (r.val - 1) ∣
      q.val * r.val + p.val * r.val + p.val * q.val) := by
  decide +kernel

private lemma val_10 : arithmeticDerivative 10 / primorialLog 10 = 1 := by
  have hpf : (10 : ℕ).primeFactors = {2, 5} := by decide +kernel
  have hD : arithmeticDerivative 10 = 7 := by
    unfold arithmeticDerivative
    rw [hpf, Finset.sum_pair (by decide)]
    have h2 : (10 : ℕ).factorization 2 = 1 := by
      have : (10 : ℕ) = 2 * 5 := rfl
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
    have h5 : (10 : ℕ).factorization 5 = 1 := by
      have : (10 : ℕ) = 2 * 5 := rfl
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]
    rw [h2, h5]
  have hL : primorialLog 10 = 7 := by
    unfold primorialLog
    rw [hpf, Finset.sum_pair (by decide)]
    have h2 : (10 : ℕ).factorization 2 = 1 := by
      have : (10 : ℕ) = 2 * 5 := rfl
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
    have h5 : (10 : ℕ).factorization 5 = 1 := by
      have : (10 : ℕ) = 2 * 5 := rfl
      rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
        Nat.Prime.factorization_self (by decide),
        Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 2)]
    rw [h2, h5, show primorial 1 = 1 by decide +kernel, show primorial 4 = 6 by decide +kernel]
  rw [hD, hL]

private lemma val_15 : arithmeticDerivative 15 / primorialLog 15 = 1 := by
  have hpf : (15 : ℕ).primeFactors = {3, 5} := by decide +kernel
  have h3 : (15 : ℕ).factorization 3 = 1 := by
    have : (15 : ℕ) = 3 * 5 := rfl
    rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self (by decide),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5)]
  have h5 : (15 : ℕ).factorization 5 = 1 := by
    have : (15 : ℕ) = 3 * 5 := rfl
    rw [this, Nat.factorization_mul (by decide) (by decide), Finsupp.add_apply,
      Nat.Prime.factorization_self (by decide),
      Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 5 ∣ 3)]
  have hD : arithmeticDerivative 15 = 8 := by
    unfold arithmeticDerivative
    rw [hpf, Finset.sum_pair (by decide), h3, h5]
  have hL : primorialLog 15 = 8 := by
    unfold primorialLog
    rw [hpf, Finset.sum_pair (by decide), h3, h5,
      show primorial 2 = 2 by decide +kernel, show primorial 4 = 6 by decide +kernel]
  rw [hD, hL]

theorem main_proof : OMA.R_oeis_a400171_R2.H1 := by
  intro k hk hcap hdvd hcase
  rcases hcase with hpp | ⟨hsf, hcard⟩
  · exact case_prime_pow hk hcap hdvd hpp
  · have hprod : ∏ p ∈ k.primeFactors, p = k := Nat.prod_primeFactors_of_squarefree hsf
    have hlen : (k.primeFactors.sort (· ≤ ·)).length = k.primeFactors.card := Finset.length_sort _
    have hpw_le : (k.primeFactors.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hnd : (k.primeFactors.sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
    have hpw : (k.primeFactors.sort (· ≤ ·)).Pairwise (· < ·) :=
      (hpw_le.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)
    have hmem : ∀ x, x ∈ k.primeFactors.sort (· ≤ ·) ↔ x ∈ k.primeFactors := fun x => Finset.mem_sort _
    rcases hl : k.primeFactors.sort (· ≤ ·) with _ | ⟨p, _ | ⟨q, _ | ⟨r, rest⟩⟩⟩
    · have h0 : k.primeFactors = ∅ := by
        ext x; rw [← hmem, hl]; simp
      rw [h0, Finset.prod_empty] at hprod; omega
    · have h1 : k.primeFactors = {p} := by
        ext x; rw [← hmem, hl]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [h1]; simp)
      rw [h1, Finset.prod_singleton] at hprod
      subst hprod
      exact case_prime_pow hk hcap hdvd hp.isPrimePow
    · have h2 : k.primeFactors = {p, q} := by
        ext x; rw [← hmem, hl]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [h2]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [h2]; simp)
      have hpq : p < q := by rw [hl] at hpw; exact (List.pairwise_cons.1 hpw).1 q (by simp)
      rw [h2, Finset.prod_pair (by omega)] at hprod
      subst hprod
      have hfp : (p * q).factorization p = 1 := sf_factorization_one hsf (by rw [h2]; simp)
      have hfq : (p * q).factorization q = 1 := sf_factorization_one hsf (by rw [h2]; simp)
      have hD : arithmeticDerivative (p * q) = q + p := by
        unfold arithmeticDerivative
        rw [h2, Finset.sum_pair (by omega), hfp, hfq, one_mul, one_mul,
          Nat.mul_div_cancel_left q hp.pos, Nat.mul_div_cancel p hq.pos]
      have hL : primorialLog (p * q) = primorial (p - 1) + primorial (q - 1) := by
        unfold primorialLog
        rw [h2, Finset.sum_pair (by omega), hfp, hfq, one_mul, one_mul]
      rw [hD, hL] at hdvd
      have hq_lt6 : q < 6 := by
        by_contra hge6
        have hq7 : 7 ≤ q := by
          have : q ≠ 6 := fun h => absurd (h ▸ hq) (by decide)
          omega
        have hbig := primorial_gt_two_mul hq hq7
        have hle := Nat.le_of_dvd (by omega) hdvd
        have := primorial_pos (p - 1)
        omega
      rcases sf_card2_check ⟨p, by omega⟩ ⟨q, hq_lt6⟩ hp hq hpq hdvd with h10 | h15
      · rw [h10] at hsf ⊢; exact ⟨by decide, val_10, hsf⟩
      · rw [h15] at hsf ⊢; exact ⟨by decide, val_15, hsf⟩
    · have hrest : rest = [] := by
        rw [hl] at hlen; simp at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hrest
      have h3 : k.primeFactors = {p, q, r} := by
        ext x; rw [← hmem, hl]; simp
      have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [h3]; simp)
      have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [h3]; simp)
      have hr : r.Prime := Nat.prime_of_mem_primeFactors (by rw [h3]; simp)
      have hpq : p < q := by rw [hl] at hpw; exact (List.pairwise_cons.1 hpw).1 q (by simp)
      have hqr : q < r := by
        rw [hl] at hpw
        exact (List.pairwise_cons.1 (List.pairwise_cons.1 hpw).2).1 r (by simp)
      rw [h3, Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega)] at hprod
      subst hprod
      have hfp : (p * (q * r)).factorization p = 1 := sf_factorization_one hsf (by rw [h3]; simp)
      have hfq : (p * (q * r)).factorization q = 1 := sf_factorization_one hsf (by rw [h3]; simp)
      have hfr : (p * (q * r)).factorization r = 1 := sf_factorization_one hsf (by rw [h3]; simp)
      have hD : arithmeticDerivative (p * (q * r)) = q * r + p * r + p * q := by
        unfold arithmeticDerivative
        rw [h3, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega), hfp, hfq, hfr,
          one_mul, one_mul, one_mul, Nat.mul_div_cancel_left (q * r) hp.pos,
          show p * (q * r) / q = p * r by rw [show p * (q * r) = p * r * q by ring, Nat.mul_div_cancel _ hq.pos],
          show p * (q * r) / r = p * q by rw [show p * (q * r) = p * q * r by ring, Nat.mul_div_cancel _ hr.pos]]
        ring
      have hL : primorialLog (p * (q * r)) = primorial (p - 1) + primorial (q - 1) + primorial (r - 1) := by
        unfold primorialLog
        rw [h3, Finset.sum_insert (by simp; omega), Finset.sum_pair (by omega), hfp, hfq, hfr,
          one_mul, one_mul, one_mul]
        ring
      rw [hD, hL] at hdvd
      exfalso
      by_cases hr29 : 29 ≤ r
      · have hbig := primorial_gt_three_sq hr hr29
        have hpos : 0 < q * r + p * r + p * q := by
          have := hp.pos; have := hq.pos; have := hr.pos; positivity
        have hle := Nat.le_of_dvd hpos hdvd
        have hlt : q * r + p * r + p * q < 3 * r ^ 2 := by nlinarith
        omega
      · exact sf_card3_small ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨r, by omega⟩ hp hq hr hpq hqr hdvd

end OMA.P_oeis_a400171_R2_H1

theorem OMA.solution : OMA.R_oeis_a400171_R2.H1 :=
  OMA.P_oeis_a400171_R2_H1.main_proof
