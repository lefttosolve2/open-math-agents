import OMAReductions.R_oeis_a215658_R1

namespace OMA.K1_oeis_a215658_H2

theorem prime_three_mod_four : ∀ N : ℕ, N % 4 = 3 → ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q ∣ N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro hN
    have hN1 : N ≠ 1 := by omega
    have hqp : N.minFac.Prime := Nat.minFac_prime hN1
    have hqd : N.minFac ∣ N := Nat.minFac_dvd N
    generalize N.minFac = q at hqp hqd
    by_cases h3 : q % 4 = 3
    · exact ⟨q, hqp, h3, hqd⟩
    · obtain ⟨M, hM⟩ := hqd
      have hq2 : q ≠ 2 := by
        intro h
        rw [h] at hM
        omega
      have hq1 : q % 4 = 1 := by
        rcases hqp.eq_two_or_odd with h | h
        · exact absurd h hq2
        · omega
      have hM3 : M % 4 = 3 := by
        have e : N % 4 = (q % 4) * (M % 4) % 4 := by
          rw [hM, Nat.mul_mod]
        rw [hq1] at e
        omega
      have hMlt : M < N := by
        have h2 : 2 * M ≤ q * M := Nat.mul_le_mul_right M hqp.two_le
        rw [← hM] at h2
        omega
      obtain ⟨r, hr, hr3, hrd⟩ := ih M hMlt hM3
      refine ⟨r, hr, hr3, ?_⟩
      rw [hM]
      exact Dvd.dvd.mul_left hrd q

theorem case_one (p q m : ℕ) [Fact p.Prime] [Fact q.Prime] (hp1 : p % 4 = 1) (hq3 : q % 4 = 3)
    (hm : m ^ 2 ≤ p) (hdvd : q ∣ p - m ^ 2) : IsSquare (q : ZMod p) := by
  have hq2 : q ≠ 2 := by omega
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp1 hq2]
  refine ⟨(m : ZMod q), ?_⟩
  have h0 : ((p - m ^ 2 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [Nat.cast_sub hm, sub_eq_zero] at h0
  rw [h0]
  push_cast
  ring

theorem case_three (p q x : ℕ) [Fact p.Prime] [hq : Fact q.Prime] (hp3 : p % 4 = 3) (hq3 : q % 4 = 3)
    (hqp : q < p) (hdvd : q ∣ x ^ 2 + p) : IsSquare (q : ZMod p) := by
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three hp3 hq3 (by omega)]
  rintro ⟨y, hy⟩
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [mul_zero, ZMod.natCast_eq_zero_iff] at hy
    have := (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out : p.Prime)).mp hy
    omega
  have h0 : ((x ^ 2 + p : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  push_cast at h0
  rw [hy] at h0
  exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hy0 (x := (x : ZMod q))
    (by rw [eq_neg_iff_add_eq_zero, ← h0]; ring) hq3

theorem core (p : ℕ) (hp : p.Prime) (h17 : 17 < p) :
    ∃ q : ℕ, q.Prime ∧ q % 4 = 3 ∧ q < p ∧ IsSquare (q : ZMod p) := by
  by_cases h41 : p = 41
  · subst h41
    exact ⟨23, by norm_num, by norm_num, by norm_num, 8, by decide⟩
  haveI := Fact.mk hp
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    · exact h
  have h8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
  rcases h8 with h8 | h8 | h8 | h8
  · -- p ≡ 1 mod 8
    have hp73 : 73 ≤ p := by
      rcases Nat.lt_or_ge p 73 with h | h
      · exfalso
        interval_cases p <;> first | omega | norm_num at hp
      · exact h
    obtain ⟨m, N, hm, hmN, hN3⟩ : ∃ m N : ℕ, m ^ 2 ≤ p ∧ p - m ^ 2 = 8 * N ∧ N % 4 = 3 := by
      rcases (show (p / 8) % 4 = 0 ∨ (p / 8) % 4 = 1 ∨ (p / 8) % 4 = 2 ∨ (p / 8) % 4 = 3 by omega)
        with h | h | h | h
      · exact ⟨3, (p - 9) / 8, by norm_num; omega, by norm_num; omega, by omega⟩
      · exact ⟨7, (p - 49) / 8, by norm_num; omega, by norm_num; omega, by omega⟩
      · exact ⟨5, (p - 25) / 8, by norm_num; omega, by norm_num; omega, by omega⟩
      · exact ⟨1, (p - 1) / 8, by norm_num; omega, by norm_num; omega, by omega⟩
    obtain ⟨q, hq, hq3, hqN⟩ := prime_three_mod_four N hN3
    haveI := Fact.mk hq
    have hNp : N < p := by omega
    have hqle : q ≤ N := Nat.le_of_dvd (by omega) hqN
    refine ⟨q, hq, hq3, by omega, case_one p q m (by omega) hq3 hm ?_⟩
    rw [hmN]
    exact Dvd.dvd.mul_left hqN 8
  · -- p ≡ 3 mod 8
    obtain ⟨x, N, hx, hxN, hN3⟩ : ∃ x N : ℕ, x ≤ 3 ∧ x ^ 2 + p = 4 * N ∧ N % 4 = 3 := by
      rcases (show (p / 8) % 2 = 0 ∨ (p / 8) % 2 = 1 by omega) with h | h
      · exact ⟨3, (p + 9) / 4, by norm_num, by norm_num; omega, by omega⟩
      · exact ⟨1, (p + 1) / 4, by norm_num, by norm_num; omega, by omega⟩
    obtain ⟨q, hq, hq3, hqN⟩ := prime_three_mod_four N hN3
    haveI := Fact.mk hq
    have hNp : N < p := by
      have : x ^ 2 ≤ 9 := by nlinarith
      omega
    have hqle : q ≤ N := Nat.le_of_dvd (by omega) hqN
    refine ⟨q, hq, hq3, by omega, case_three p q x (by omega) hq3 (by omega) ?_⟩
    rw [hxN]
    exact Dvd.dvd.mul_left hqN 4
  · -- p ≡ 5 mod 8
    obtain ⟨m, N, hm, hmN, hN3⟩ : ∃ m N : ℕ, m ^ 2 ≤ p ∧ p - m ^ 2 = 4 * N ∧ N % 4 = 3 := by
      rcases (show (p / 8) % 2 = 0 ∨ (p / 8) % 2 = 1 by omega) with h | h
      · exact ⟨3, (p - 9) / 4, by norm_num; omega, by norm_num; omega, by omega⟩
      · exact ⟨1, (p - 1) / 4, by norm_num; omega, by norm_num; omega, by omega⟩
    obtain ⟨q, hq, hq3, hqN⟩ := prime_three_mod_four N hN3
    haveI := Fact.mk hq
    have hNp : N < p := by omega
    have hqle : q ≤ N := Nat.le_of_dvd (by omega) hqN
    refine ⟨q, hq, hq3, by omega, case_one p q m (by omega) hq3 hm ?_⟩
    rw [hmN]
    exact Dvd.dvd.mul_left hqN 4
  · -- p ≡ 7 mod 8
    obtain ⟨x, N, hx, hxN, hN3⟩ : ∃ x N : ℕ, x ≤ 7 ∧ x ^ 2 + p = 8 * N ∧ N % 4 = 3 := by
      rcases (show (p / 8) % 4 = 0 ∨ (p / 8) % 4 = 1 ∨ (p / 8) % 4 = 2 ∨ (p / 8) % 4 = 3 by omega)
        with h | h | h | h
      · exact ⟨7, (p + 49) / 8, by norm_num, by norm_num; omega, by omega⟩
      · exact ⟨3, (p + 9) / 8, by norm_num, by norm_num; omega, by omega⟩
      · exact ⟨1, (p + 1) / 8, by norm_num, by norm_num; omega, by omega⟩
      · exact ⟨5, (p + 25) / 8, by norm_num, by norm_num; omega, by omega⟩
    obtain ⟨q, hq, hq3, hqN⟩ := prime_three_mod_four N hN3
    haveI := Fact.mk hq
    have hNp : N < p := by
      have : x ^ 2 ≤ 49 := by nlinarith
      omega
    have hqle : q ≤ N := Nat.le_of_dvd (by omega) hqN
    refine ⟨q, hq, hq3, by omega, case_three p q x (by omega) hq3 (by omega) ?_⟩
    rw [hxN]
    exact Dvd.dvd.mul_left hqN 8

end OMA.K1_oeis_a215658_H2

theorem OMA.solution : OMA.R_oeis_a215658_R1.H2 :=
  fun p hp h17 => OMA.K1_oeis_a215658_H2.core p hp h17
