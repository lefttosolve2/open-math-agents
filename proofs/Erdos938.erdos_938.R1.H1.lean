import OMAReductions.R_Erdos938_erdos_938_R1
import Mathlib

open Nat

theorem OMA.solution : OMA.R_Erdos938_erdos_938_R1.H1 := by
  rintro ⟨B, hB⟩
  have hiff : ∀ n : ℕ, Nat.Powerful n ↔ ∃ u v : ℕ, u ^ 2 * v ^ 3 = n := by
    intro n
    constructor
    · intro hP
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact ⟨0, 0, by norm_num⟩
      obtain ⟨a, b, ha, hb, hab, hsq⟩ := Nat.sq_mul_squarefree_of_pos hn
      have hdvd : a ∣ b := by
        rw [← Nat.factorization_le_iff_dvd ha.ne' hb.ne', Finsupp.le_def]
        intro p
        by_cases hpa : a.factorization p = 0
        · rw [hpa]; exact Nat.zero_le _
        have hp : p.Prime := by
          have : p ∈ a.factorization.support := Finsupp.mem_support_iff.2 hpa
          rw [Nat.support_factorization] at this
          exact Nat.prime_of_mem_primeFactors this
        have h1 : a.factorization p ≤ 1 := by
          by_contra h
          push_neg at h
          have h2 : p ^ 2 ∣ a := (hp.pow_dvd_iff_le_factorization ha.ne').2 h
          have := hsq p (by rw [← pow_two]; exact h2)
          exact hp.not_isUnit this
        have hpn : p ∈ n.primeFactors := by
          refine Nat.mem_primeFactors.2 ⟨hp, ?_, hn.ne'⟩
          rw [← hab]
          exact (Nat.dvd_of_factorization_pos hpa).trans (dvd_mul_left a (b ^ 2))
        have h2 := hP p hpn
        rw [hp.pow_dvd_iff_le_factorization hn.ne', ← hab,
          Nat.factorization_mul (by positivity) ha.ne', Nat.factorization_pow] at h2
        simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h2
        omega
      obtain ⟨c, rfl⟩ := hdvd
      exact ⟨c, a, by rw [← hab]; ring⟩
    · rintro ⟨u, v, rfl⟩ p hp
      have hp' := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      rcases (Nat.Prime.dvd_mul hp').1 hpd with h | h
      · exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow h) 2) _
      · have : p ^ 2 ∣ v ^ 3 :=
          (pow_dvd_pow_of_dvd (hp'.dvd_of_dvd_pow h) 2).trans (pow_dvd_pow v (by norm_num))
        exact Dvd.dvd.mul_left this _
  have hinf : (Set.ofPred Nat.Powerful).Infinite := by
    apply Set.infinite_of_not_bddAbove
    rintro ⟨N, hN⟩
    have hm : (N + 1) ^ 2 ∈ Set.ofPred Nat.Powerful := (hiff _).2 ⟨N + 1, 1, by ring⟩
    have := hN hm
    nlinarith
  have hmono := Nat.nth_strictMono hinf
  apply Set.Finite.subset (Finset.finite_toSet ((Finset.range (B + 1)).powerset))
  rintro P ⟨hAP, k, rfl⟩
  simp only [Finset.coe_powerset, Set.mem_preimage, Set.mem_powerset_iff, Finset.coe_subset]
  have hab : nth Nat.Powerful k < nth Nat.Powerful (k + 1) := hmono (by omega)
  have hbc : nth Nat.Powerful (k + 1) < nth Nat.Powerful (k + 2) := hmono (by omega)
  have hpow : ∀ j, ∃ u v : ℕ, u ^ 2 * v ^ 3 = nth Nat.Powerful j :=
    fun j => (hiff _).1 (Nat.nth_mem_of_infinite hinf j)
  have hAP' : nth Nat.Powerful k + nth Nat.Powerful (k + 2) = 2 * nth Nat.Powerful (k + 1) := by
    obtain ⟨x, d, -, hs⟩ := hAP
    have mem : ∀ y ∈ ({nth Nat.Powerful k, nth Nat.Powerful (k + 1), nth Nat.Powerful (k + 2)} :
        Finset ℕ), y = x ∨ y = x + d ∨ y = x + 2 * d := by
      intro y hy
      have hy' : y ∈ ((({nth Nat.Powerful k, nth Nat.Powerful (k + 1),
          nth Nat.Powerful (k + 2)} : Finset ℕ)) : Set ℕ) := hy
      rw [hs] at hy'
      obtain ⟨n, hn, hxn⟩ := hy'
      have hn3 : n < 3 := by exact_mod_cast hn
      interval_cases n <;> simp at hxn <;> omega
    have h1 := mem (nth Nat.Powerful k) (by simp)
    have h2 := mem (nth Nat.Powerful (k + 1)) (by simp)
    have h3 := mem (nth Nat.Powerful (k + 2)) (by simp)
    rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> rcases h3 with h3 | h3 | h3 <;>
      omega
  have hcB : nth Nat.Powerful (k + 2) ≤ B := by
    refine hB _ _ _ hab hbc hAP' (hpow k) (hpow (k + 1)) (hpow (k + 2)) ?_
    intro m ham hmc hmb u v huv
    have hm : Nat.Powerful m := (hiff m).2 ⟨u, v, huv⟩
    have hmeq := Nat.nth_count hm
    rw [← hmeq] at ham hmc hmb
    rw [hmono.lt_iff_lt] at ham hmc
    exact hmb (by congr 1; omega)
  intro y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hy
  rw [Finset.mem_range]
  rcases hy with rfl | rfl | rfl <;> omega
