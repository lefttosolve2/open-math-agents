import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R3
open OMA.R_Erdos1052_erdos_1052_R2 (mem_udiv self_mem_udiv proper_eq_erase factorization_of_mem_udiv ppart_ne_zero factorization_ppart primeFactors_ppart ppart_mem_udiv eq_ppart_of_mem_udiv)

namespace OMA.SWMaster
open Finset

theorem prod_eq_two_mul {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hsum : ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
    rw [proper_eq_erase] at hs
    have hadd := Finset.sum_erase_add (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors)
      (fun d => d) (self_mem_udiv hn)
    omega
  rw [← hsum, Finset.prod_one_add]
  symm
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem odd_prime_two_dvd {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    2 ∣ 1 + p ^ e := by
  have ho : Odd (p ^ e) := (hp.odd_of_ne_two hp2).pow
  obtain ⟨k, hk⟩ := ho
  exact ⟨k + 1, by omega⟩

theorem two_mem_pf {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) : 2 ∈ n.primeFactors := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hprod := prod_eq_two_mul h
  by_contra h2
  have hne1 : n ≠ 1 := by
    rintro rfl
    have h1 := h.1
    simp [Erdos1052.properUnitaryDivisors] at h1
  have hne : n.primeFactors.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hemp, Finset.prod_empty] at this
    exact hne1 this
  have h2pow : 2 ^ n.primeFactors.card ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    exact odd_prime_two_dvd (Nat.prime_of_mem_primeFactors hp) hp2
  rw [hprod] at h2pow
  have hndvd2 : ¬ 2 ∣ n := fun hd => h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
  have hcard1 : n.primeFactors.card = 1 := by
    by_contra hne_one
    have hge2 : 2 ≤ n.primeFactors.card := by
      have := hne.card_pos; omega
    have h4 : 4 ∣ 2 * n := (Nat.pow_dvd_pow 2 hge2).trans h2pow
    obtain ⟨m, hm⟩ := h4
    exact hndvd2 ⟨m, by omega⟩
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hcard1
  have hn_eq : n = p ^ n.factorization p := by
    have := Nat.prod_primeFactors_pow_factorization hn0
    rw [hp_eq, Finset.prod_singleton] at this
    exact this
  rw [hp_eq, Finset.prod_singleton] at hprod
  have hp_mem : p ∈ n.primeFactors := by rw [hp_eq]; exact Finset.mem_singleton_self p
  have hp_gt : 1 < p ^ n.factorization p := by
    have hpp := Nat.prime_of_mem_primeFactors hp_mem
    have hpe : 0 < n.factorization p :=
      hpp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp_mem)
    exact one_lt_pow₀ hpp.one_lt hpe.ne'
  have : 1 + p ^ n.factorization p = 2 * p ^ n.factorization p := hprod.trans (congrArg (2 * ·) hn_eq)
  omega

theorem split3 {M : Type*} [CommMonoid M] {n : ℕ} (h2 : 2 ∈ n.primeFactors) (f : ℕ → M) :
    ∏ p ∈ n.primeFactors, f p = f 2 *
      ((∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), f p) *
        ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), f p) := by
  rw [← Finset.mul_prod_erase _ _ h2]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not (n.primeFactors.erase 2)
    (fun p => n.factorization p ≠ 1)]
  congr 1
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
  · apply Finset.prod_congr _ (fun _ _ => rfl)
    ext p; simp only [Finset.mem_filter, Finset.mem_erase, not_not]; tauto

end OMA.SWMaster

open OMA.SWMaster in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro n h
  have hn0 : n ≠ 0 := h.2.ne'
  have h2 := two_mem_pf h
  set P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) with hP
  set Q := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1) with hQ
  refine ⟨?_, ?_⟩
  · rw [← Finset.prod_pow]
    apply Finset.prod_le_prod' 
    intro q hq
    obtain ⟨hqpf, -, hq1⟩ := Finset.mem_filter.mp hq
    have hqp := Nat.prime_of_mem_primeFactors hqpf
    have hpos : 0 < n.factorization q :=
      hqp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hqpf)
    exact Nat.pow_le_pow_right hqp.pos (by omega)
  · have hQe : ∀ p ∈ Q, n.factorization p = 1 := fun p hp => (Finset.mem_filter.mp hp).2.2
    have hn := Nat.prod_primeFactors_pow_factorization hn0
    rw [split3 h2 (fun p => p ^ n.factorization p),
      Finset.prod_congr rfl (fun p hp => by rw [hQe p hp, pow_one]) (s₁ := Q)] at hn
    have h2n := prod_eq_two_mul h
    rw [split3 h2 (fun p => 1 + p ^ n.factorization p),
      Finset.prod_congr rfl (fun p hp => by rw [hQe p hp, pow_one]) (s₁ := Q)] at h2n
    have hZ : (∏ p ∈ Q, (p : ℚ)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro p hp
      exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
    have hY : (((1 + 2 ^ n.factorization 2) * ∏ q ∈ P, (1 + q ^ n.factorization q) : ℕ) : ℚ) ≠ 0 := by
      have : 0 < (1 + 2 ^ n.factorization 2) * ∏ q ∈ P, (1 + q ^ n.factorization q) :=
        Nat.mul_pos (by positivity) (Finset.prod_pos (fun q _ => by positivity))
      exact_mod_cast this.ne'
    have hR : ∏ p ∈ Q, (1 + (p : ℚ)⁻¹) = (∏ p ∈ Q, ((1 + p : ℕ) : ℚ)) / ∏ p ∈ Q, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have : (p : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
      push_cast
      field_simp
      try ring
    rw [hR, div_eq_div_iff hY hZ]
    have key : 2 * (2 ^ n.factorization 2 * ∏ q ∈ P, q ^ n.factorization q) * ∏ p ∈ Q, p =
        (1 + 2 ^ n.factorization 2) * (∏ q ∈ P, (1 + q ^ n.factorization q)) * ∏ p ∈ Q, (1 + p) := by
      calc 2 * (2 ^ n.factorization 2 * ∏ q ∈ P, q ^ n.factorization q) * ∏ p ∈ Q, p
          = 2 * (2 ^ n.factorization 2 * ((∏ q ∈ P, q ^ n.factorization q) * ∏ p ∈ Q, p)) := by ring
        _ = 2 * n := congrArg (2 * ·) hn.symm
        _ = (1 + 2 ^ n.factorization 2) * ((∏ q ∈ P, (1 + q ^ n.factorization q)) * ∏ p ∈ Q, (1 + p)) := h2n.symm
        _ = _ := by ring
    have := congrArg (fun x : ℕ => (x : ℚ)) key
    push_cast at this ⊢
    linear_combination this
