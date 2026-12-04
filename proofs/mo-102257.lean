import OMAStatements.S_mo_102257
import Mathlib

open Polynomial

theorem OMA_mo_102257_diff (f : ℚ[X]) (y : ℤ → ℤ) (hy : ∀ x : ℤ, f.eval (x : ℚ) = (y x : ℚ))
    (p t : ℕ) (hp : p.Prime) (hdeg : f.natDegree < p ^ t) (x : ℤ) :
    (p : ℤ) ∣ y (x + (p ^ t : ℕ)) + (-1) ^ (p ^ t) * y x := by
  have h0 := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hdeg) (x : ℚ)
  rw [fwdDiff_iter_eq_sum_shift] at h0
  simp only [nsmul_eq_mul, mul_one, Pi.zero_apply] at h0
  have hS : (∑ k ∈ Finset.range (p ^ t + 1),
      ((-1 : ℤ) ^ (p ^ t - k) * ((p ^ t).choose k : ℤ)) * y (x + k)) = 0 := by
    have : ((∑ k ∈ Finset.range (p ^ t + 1),
        ((-1 : ℤ) ^ (p ^ t - k) * ((p ^ t).choose k : ℤ)) * y (x + k) : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← h0]
      apply Finset.sum_congr rfl
      intro k _
      rw [zsmul_eq_mul, show ((x : ℚ) + (k : ℚ)) = ((x + k : ℤ) : ℚ) by push_cast; ring, hy]
      push_cast
      ring
    exact_mod_cast this
  obtain ⟨M, hM⟩ : ∃ M, p ^ t = M + 1 := ⟨p ^ t - 1, by have := Nat.one_le_pow t p hp.pos; omega⟩
  rw [hM, Finset.sum_range_succ, Finset.sum_range_succ'] at hS
  have hmid : (p : ℤ) ∣ ∑ k ∈ Finset.range M,
      ((-1 : ℤ) ^ (M + 1 - (k + 1)) * ((M + 1).choose (k + 1) : ℤ)) * y (x + ((k + 1 : ℕ) : ℤ)) := by
    apply Finset.dvd_sum
    intro k hk
    rw [Finset.mem_range] at hk
    have : p ∣ (M + 1).choose (k + 1) := by
      rw [← hM]
      exact hp.dvd_choose_pow (by omega) (by omega)
    obtain ⟨c, hc⟩ := this
    exact ⟨(-1 : ℤ) ^ (M + 1 - (k + 1)) * c * y (x + ((k + 1 : ℕ) : ℤ)), by rw [hc]; push_cast; ring⟩
  rw [hM]
  have e1 : ((-1 : ℤ) ^ (M + 1 - (0 : ℕ)) * ((M + 1).choose 0 : ℤ)) * y (x + ((0 : ℕ) : ℤ)) =
      (-1) ^ (M + 1) * y x := by simp
  have e2 : ((-1 : ℤ) ^ (M + 1 - (M + 1)) * ((M + 1).choose (M + 1) : ℤ)) * y (x + ((M + 1 : ℕ) : ℤ)) =
      y (x + ((M + 1 : ℕ) : ℤ)) := by simp
  rw [e1, e2] at hS
  have : y (x + ((M + 1 : ℕ) : ℤ)) + (-1) ^ (M + 1) * y x = -(∑ k ∈ Finset.range M,
      ((-1 : ℤ) ^ (M + 1 - (k + 1)) * ((M + 1).choose (k + 1) : ℤ)) * y (x + ((k + 1 : ℕ) : ℤ))) := by
    linarith
  rw [this]
  exact (dvd_neg).2 hmid

theorem OMA_mo_102257_npow (n m : ℕ) (hn : 1 < n) (hm : 1 < m)
    (H : ∀ a : ℕ → ℤ, ∃ f : Polynomial ℚ, ∀ x : ℤ, ∃ y : ℤ,
        f.eval (x : ℚ) = (y : ℚ) ∧
          ∀ i : ℕ, 1 ≤ i → i ≤ n → x ≡ (i : ℤ) [ZMOD (n : ℤ)] → y ≡ a i [ZMOD (m : ℤ)])
    (p : ℕ) (hp : p.Prime) (hpm : p ∣ m) : ∃ t, n ∣ p ^ t := by
  classical
  obtain ⟨f, hf⟩ := H (fun i => if n ∣ i then 1 else 0)
  choose y hy using hf
  have hdeg : f.natDegree < p ^ (f.natDegree + 1) :=
    lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt) (Nat.pow_le_pow_right hp.pos (Nat.le_succ _))
  refine ⟨f.natDegree + 1, ?_⟩
  set N := p ^ (f.natDegree + 1) with hN
  by_contra hnN
  have hd := OMA_mo_102257_diff f y (fun x => (hy x).1) p (f.natDegree + 1) hp hdeg 0
  rw [zero_add] at hd
  -- y 0 is 1 mod m
  have h0 : y 0 ≡ 1 [ZMOD (m : ℤ)] := by
    have := (hy 0).2 n (by omega) le_rfl (Int.modEq_iff_dvd.2 ⟨1, by ring⟩)
    simpa using this
  -- y N is 0 mod m
  have hi1 : 1 ≤ N % n := by
    rcases Nat.eq_zero_or_pos (N % n) with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero h) hnN
    · exact h
  have hi2 : N % n ≤ n := (Nat.mod_lt _ (by omega)).le
  have hNi : ((N : ℕ) : ℤ) ≡ ((N % n : ℕ) : ℤ) [ZMOD (n : ℤ)] := by
    push_cast
    exact (Int.mod_modEq _ _).symm
  have hN0 : y (N : ℤ) ≡ 0 [ZMOD (m : ℤ)] := by
    have := (hy (N : ℤ)).2 (N % n) hi1 hi2 hNi
    have hnd : ¬ n ∣ N % n := by
      intro h
      have := Nat.le_of_dvd (by omega) h
      have := Nat.mod_lt N (show n > 0 by omega)
      omega
    simpa [hnd] using this
  have hpm' : (p : ℤ) ∣ (m : ℤ) := Int.natCast_dvd_natCast.2 hpm
  have h0p : (p : ℤ) ∣ 1 - y 0 := hpm'.trans (Int.ModEq.dvd h0)
  have hNp : (p : ℤ) ∣ 0 - y (N : ℤ) := hpm'.trans (Int.ModEq.dvd hN0)
  have : (p : ℤ) ∣ (-1) ^ N := by
    have e : (-1 : ℤ) ^ N = (y (N : ℤ) + (-1) ^ N * y 0) - (y (N : ℤ) - 0) + (-1) ^ N * (1 - y 0) := by ring
    rw [e]
    exact dvd_add (dvd_sub hd (by simpa using (dvd_neg.2 hNp))) (dvd_mul_of_dvd_right h0p _)
  have h1 : (p : ℤ) ∣ 1 := by
    have := dvd_mul_of_dvd_left this ((-1 : ℤ) ^ N)
    rwa [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow] at this
  have := Int.natCast_dvd_natCast.1 (by simpa using h1 : (p : ℤ) ∣ ((1 : ℕ) : ℤ))
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

theorem OMA.solution : type_of% @OMA.S_mo_102257.main := by
  intro n m hn hm H
  set p := m.minFac with hpdef
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpm : p ∣ m := Nat.minFac_dvd m
  obtain ⟨t, ht⟩ := OMA_mo_102257_npow n m hn hm H p hp hpm
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 ht
  have hk1 : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, pow_zero] at hk; omega
    · exact h
  have huniq : ∀ r : ℕ, r.Prime → r ∣ m → r = p := by
    intro r hr hrm
    obtain ⟨t', ht'⟩ := OMA_mo_102257_npow n m hn hm H r hr hrm
    have hpn : p ∣ n := by rw [hk]; exact dvd_pow_self p (by omega)
    have := hp.dvd_of_dvd_pow (hpn.trans ht')
    exact ((Nat.prime_dvd_prime_iff_eq hp hr).1 this).symm
  have hpp : IsPrimePow m := by
    rw [isPrimePow_iff_unique_prime_dvd]
    exact ⟨p, ⟨hp, hpm⟩, fun r hr => huniq r hr.1 hr.2⟩
  obtain ⟨q, l, hq, -, hql⟩ := hpp
  have hq' : q.Prime := Nat.prime_iff.2 hq
  have hqm : q ∣ m := by rw [← hql]; exact dvd_pow_self q (by rintro rfl; rw [pow_zero] at hql; omega)
  have hqp := huniq q hq' hqm
  exact ⟨p, k, l, hp, hk, by rw [← hql, hqp]⟩