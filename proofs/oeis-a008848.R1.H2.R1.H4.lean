import OMAReductions.R_oeis_a008848_R1_H2_R1

open Finset

theorem OMA.geom_block (x u v : ℕ) :
    ∑ i ∈ range (u * v), x ^ i = (∑ i ∈ range u, x ^ i) * ∑ j ∈ range v, (x ^ u) ^ j := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ (fun j => (x ^ u) ^ j), mul_add]
    congr 1
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [pow_add, pow_mul, mul_comm]

theorem OMA.geom_big (x u : ℕ) (hu : 2 ≤ u) : 1 + x ≤ ∑ i ∈ range u, x ^ i := by
  have h : ∑ i ∈ range 2, x ^ i ≤ ∑ i ∈ range u, x ^ i :=
    sum_le_sum_of_subset (range_mono hu)
  simpa [sum_range_succ] using h

theorem OMA.pp_factor {q a A B : ℕ} (hq : q.Prime) (h : A * B = q ^ a) (hA : 1 < A) :
    q ∣ A ∧ ∃ b, A = q ^ b := by
  obtain ⟨b, _, hb⟩ := (Nat.dvd_prime_pow hq).1 ⟨B, h.symm⟩
  refine ⟨?_, b, hb⟩
  rcases Nat.eq_zero_or_pos b with h0 | h0
  · rw [h0, pow_zero] at hb; omega
  · rw [hb]; exact dvd_pow_self q h0.ne'

theorem OMA.split_dvd {p q a u v : ℕ} (hp : p.Prime) (hq : q.Prime) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h : ∑ i ∈ range (u * v), p ^ i = q ^ a) : q ∣ v ∧ (p : ZMod q) ^ u = 1 := by
  rw [OMA.geom_block] at h
  have h2 := hp.two_le
  have hA : 1 < ∑ i ∈ range u, p ^ i := by
    have := OMA.geom_big p u hu; omega
  have hB : 1 < ∑ j ∈ range v, (p ^ u) ^ j := by
    have := OMA.geom_big (p ^ u) v hv
    have : 0 < p ^ u := pow_pos hp.pos u
    omega
  have dA := (OMA.pp_factor hq h hA).1
  have dB := (OMA.pp_factor hq ((mul_comm _ _).trans h) hB).1
  have e1 : (p : ZMod q) ^ u = 1 := by
    have z : ((∑ i ∈ range u, p ^ i : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dA
    push_cast at z
    have g := geom_sum_mul (p : ZMod q) u
    rw [z, zero_mul] at g
    exact sub_eq_zero.1 g.symm
  refine ⟨?_, e1⟩
  have z : ((∑ j ∈ range v, (p ^ u) ^ j : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 dB
  push_cast at z
  rw [e1] at z
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at z
  exact (ZMod.natCast_eq_zero_iff _ _).1 z

theorem OMA.repunit_len {p q a n : ℕ} (hp : p.Prime) (hq : q.Prime) (hn : 3 ≤ n) (hodd : Odd n)
    (h : ∑ i ∈ range n, p ^ i = q ^ a) : n.Prime := by
  by_contra hnp
  have hr : (n.minFac).Prime := Nat.minFac_prime (by omega)
  obtain ⟨v, hv⟩ := Nat.minFac_dvd n
  have hv2 : 2 ≤ v := by
    rcases v with _ | _ | v
    · omega
    · rw [Nat.zero_add, mul_one] at hv
      exact absurd (hv ▸ hr) hnp
    · omega
  have s1 := (OMA.split_dvd hp hq hr.two_le hv2 (hv ▸ h)).1
  have s2 := (OMA.split_dvd hp hq hv2 hr.two_le (by rw [mul_comm, ← hv]; exact h)).1
  have hqr : q = n.minFac := (Nat.prime_dvd_prime_iff_eq hq hr).1 s2
  rw [← hqr] at hv
  have hq2 := hq.two_le
  have s3 := OMA.split_dvd hp hq hq2 hv2 (hv ▸ h)
  have : Fact q.Prime := ⟨hq⟩
  have hp1 : (p : ZMod q) = 1 := by
    have := s3.2
    rwa [ZMod.pow_card] at this
  have hqodd : Odd q := hodd.of_dvd_nat ⟨v, hv⟩
  have hmod : p % q = 1 := by
    have e : ((p : ℕ) : ZMod q) = ((1 : ℕ) : ZMod q) := by rw [hp1, Nat.cast_one]
    rw [ZMod.natCast_eq_natCast_iff'] at e
    rwa [Nat.mod_eq_of_lt (show 1 < q by omega)] at e
  have hpt : p = 1 + q * (p / q) := by
    have := Nat.mod_add_div p q
    omega
  have hpq : q < p := by
    rcases Nat.eq_zero_or_pos (p / q) with h0 | h0
    · rw [h0] at hpt
      have := hp.two_le
      omega
    · have := Nat.le_mul_of_pos_right q h0
      omega
  have hA : q < ∑ i ∈ range q, p ^ i := by
    have := OMA.geom_big p q hq2; omega
  have h' : ∑ i ∈ range (q * v), p ^ i = q ^ a := hv ▸ h
  rw [OMA.geom_block] at h'
  obtain ⟨_, b, hb⟩ := OMA.pp_factor hq h' (by omega)
  have hb2 : 2 ≤ b := by
    by_contra hc
    have : q ^ b ≤ q ^ 1 := Nat.pow_le_pow_right hq.pos (by omega)
    rw [pow_one] at this
    omega
  have d2 : (q : ℤ) ^ 2 ∣ ((∑ i ∈ range q, p ^ i : ℕ) : ℤ) := by
    rw [hb]; push_cast; exact pow_dvd_pow _ hb2
  have d3 := odd_sq_dvd_geom_sum₂_sub (1 : ℤ) ((p / q : ℕ) : ℤ) hqodd
  have e : ∑ i ∈ range q, (1 + (q : ℤ) * ((p / q : ℕ) : ℤ)) ^ i * 1 ^ (q - 1 - i)
      = ((∑ i ∈ range q, p ^ i : ℕ) : ℤ) := by
    have c : (p : ℤ) = 1 + (q : ℤ) * ((p / q : ℕ) : ℤ) := by exact_mod_cast hpt
    rw [← c]
    simp only [one_pow, mul_one, Nat.cast_sum, Nat.cast_pow]
  rw [e, one_pow, mul_one] at d3
  have d4 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    have := dvd_sub d2 d3
    rwa [sub_sub_cancel] at this
  have d5 : q ^ 2 ∣ q := by exact_mod_cast d4
  have := Nat.le_of_dvd hq.pos d5
  have : q < q ^ 2 := by
    calc q = q ^ 1 := (pow_one q).symm
      _ < q ^ 2 := Nat.pow_lt_pow_right (by omega) (by omega)
  omega

theorem OMA.solution : OMA.R_oeis_a008848_R1_H2_R1.H4 := by
  intro p q e a hp hq he h
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp] at h
  exact OMA.repunit_len hp hq (by omega) ⟨e, rfl⟩ h
