import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1

-- Credit: @NathanNT
open Finset OMA.R_Erdos1052_erdos_1052_R4

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R3_H3_R1_H1_R2_H3_R1.H1 := by
  intro n hn q hq hmult hpartner
  let p := 2 * q - 1
  let F (r : ℕ) := 1 + r ^ n.factorization r
  have pq := Nat.prime_of_mem_primeFactors hq
  have hp : p ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    exact (show n.factorization p = 1 from hpartner).trans_ne one_ne_zero
  have fp : F p = 2 * q := by
    have := pq.pos
    unfold F p
    rw [hpartner, pow_one]
    omega
  -- Cancel the full partner factor, including the 2 even when q = 2.
  have bal : (2 * q) * (∏ r ∈ n.primeFactors.erase p, F r) = 2 * n := by
    rw [← fp, mul_prod_erase _ _ hp]
    exact balance_eq hn
  have sq : q ^ 2 ∣ n := (pq.pow_dvd_iff_le_factorization hn.2.ne').mpr hmult
  have rem : q ∣ ∏ r ∈ n.primeFactors.erase p, F r := by
    obtain ⟨k, hk⟩ := sq
    refine ⟨k, Nat.eq_of_mul_eq_mul_left (show 0 < 2 * q from Nat.mul_pos
      (by decide) pq.pos) ?_⟩
    rw [bal, hk]
    ring
  obtain ⟨r, hr, hd⟩ := (pq.prime.dvd_finsetProd_iff F).mp rem
  obtain ⟨hne, hrn⟩ := mem_erase.mp hr
  exact ⟨r, hrn, hne, by simpa only [F, add_comm] using hd⟩
