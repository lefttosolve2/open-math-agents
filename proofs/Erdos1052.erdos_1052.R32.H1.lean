import OMAReductions.R_Erdos1052_erdos_1052_R32

namespace A7E1052R32

open Finset

theorem odd_case (p a : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ 2 ^ a + 1) (ha : ¬ Even a) :
    p % 8 = 1 ∨ p % 8 = 3 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).mpr hdvd
  push_cast at h0
  rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
  · exact absurd (even_two_mul k) ha
  · have hsq : IsSquare (-2 : ZMod p) := ⟨2 ^ (k + 1), by linear_combination (-2 : ZMod p) * h0⟩
    exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq

theorem no_dvd (p a : ℕ) (hp : p.Prime) (h8 : 8 ∣ 1 + p) : ¬ p ∣ 2 ^ a + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  by_cases ha : Even a
  · obtain ⟨k, rfl⟩ := ha
    have h0 := (ZMod.natCast_eq_zero_iff (2 ^ (k + k) + 1) p).mpr hdvd
    push_cast at h0
    have hsq : IsSquare (-1 : ZMod p) := ⟨2 ^ k, by linear_combination (-1 : ZMod p) * h0⟩
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp hsq
    omega
  · have h := odd_case p a hp (by omega) hdvd ha
    omega

theorem donor (r p a : ℕ) (hr : r.Prime) (h7 : r % 8 = 7) (hdvd : r ∣ 1 + p ^ a) :
    ¬ IsSquare (p : ZMod r) ∧ Odd a := by
  have : Fact r.Prime := ⟨hr⟩
  have h0 := (ZMod.natCast_eq_zero_iff (1 + p ^ a) r).mpr hdvd
  push_cast at h0
  have hneg : ¬ IsSquare (-1 : ZMod r) := by
    intro h
    have h4 := ZMod.exists_sq_eq_neg_one_iff.mp h
    omega
  constructor
  · rintro ⟨x, hx⟩
    apply hneg
    refine ⟨x ^ a, ?_⟩
    rw [hx] at h0
    linear_combination -h0
  · rcases Nat.even_or_odd a with ha | ha
    · obtain ⟨k, rfl⟩ := ha
      exfalso
      apply hneg
      refine ⟨(p : ZMod r) ^ k, ?_⟩
      rw [pow_add] at h0
      linear_combination -h0
    · exact ha

theorem not_dvd_self (r a : ℕ) (hr : r.Prime) (h7 : r % 8 = 7) : ¬ r ∣ 1 + r ^ a := by
  intro h
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero] at h
    have := Nat.le_of_dvd (by norm_num) h
    omega
  · have h1 : r ∣ r ^ a := dvd_pow_self r ha.ne'
    have h2 : r ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at h)
    exact hr.not_dvd_one h2

theorem step : OMA.R_Erdos1052_erdos_1052_R32.H1 := by
  intro n hn h2 _ hprod r hr h7
  have hn0 : n ≠ 0 := hn.ne'
  have hr2 : r ≠ 2 := by omega
  have hA : ¬ r ∣ 1 + 2 ^ n.factorization 2 := by
    rw [add_comm]
    exact no_dvd r _ hr (by omega)
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hcons : n.factorization r =
      ∑ p ∈ (n.primeFactors.erase 2).erase r, (1 + p ^ n.factorization p).factorization r := by
    have hf := congrArg (fun m => m.factorization r) hprod
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply,
      Nat.factorization_mul (by norm_num) hn0, Finsupp.add_apply,
      Nat.Prime.factorization Nat.prime_two, Finsupp.single_apply, if_neg (Ne.symm hr2),
      zero_add] at hf
    rw [← hf, Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization r) _
        (Nat.factorization_eq_zero_of_not_dvd (not_dvd_self r _ hr h7)),
      Finset.sum_erase (f := fun p => (1 + p ^ n.factorization p).factorization r) _
        (Nat.factorization_eq_zero_of_not_dvd hA)]
  have hdon : ∀ p ∈ (n.primeFactors.erase 2).erase r,
      r ∣ 1 + p ^ n.factorization p →
      ¬ IsSquare (p : ZMod r) ∧ Odd (n.factorization p) :=
    fun p _ hd => donor r p _ hr h7 hd
  refine ⟨hA, hcons, hdon, fun hrn => ?_⟩
  have hpos := hr.factorization_pos_of_dvd hn0 hrn
  rw [hcons] at hpos
  obtain ⟨q, hq, hq0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
  have hd := Nat.dvd_of_factorization_pos hq0
  exact ⟨q, hq, (hdon q hq hd).1, (hdon q hq hd).2, hd⟩

end A7E1052R32

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R32.H1 := A7E1052R32.step
