import OMAReductions.R_mse_3534503_R2

-- Step mse-3534503.R2.H1: hypothesis H1 of reduction mse-3534503.R2
-- Credit: @ehsanmok

private theorem geom_pow_eq_one {q p r : ℕ} [Fact q.Prime]
    (h : q ∣ ∑ i ∈ Finset.range r, p ^ i) : (p : ZMod q) ^ r = 1 := by
  have h0 : ((∑ i ∈ Finset.range r, p ^ i : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 h
  have hg : (∑ i ∈ Finset.range r, (p : ZMod q) ^ i) * ((p : ZMod q) - 1) =
      (p : ZMod q) ^ r - 1 := geom_sum_mul _ _
  push_cast at h0
  rw [h0, zero_mul] at hg
  exact (sub_eq_zero.mp hg.symm)

private theorem geom_dvd_len {q p r : ℕ} [Fact q.Prime]
    (h : q ∣ ∑ i ∈ Finset.range r, p ^ i) (h1 : (p : ZMod q) = 1) : q ∣ r := by
  have h0 : ((∑ i ∈ Finset.range r, p ^ i : ℕ) : ZMod q) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).2 h
  push_cast at h0
  rw [h1] at h0
  simp only [one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h0
  exact (ZMod.natCast_eq_zero_iff _ _).1 h0

private theorem geom_big {p r q : ℕ} (hr : r.Prime) (hq : q.Prime)
    (h : q ∣ ∑ i ∈ Finset.range r, p ^ i) (hne : q ≠ r) : r < q := by
  haveI := Fact.mk hq
  haveI := Fact.mk hr
  have hpow := geom_pow_eq_one (q := q) h
  have hz1 : (p : ZMod q) ≠ 1 := by
    intro h1
    exact hne ((Nat.prime_dvd_prime_iff_eq hq hr).1 (geom_dvd_len h h1))
  have hord : orderOf (p : ZMod q) = r := orderOf_eq_prime hpow hz1
  have hz0 : (p : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hr.ne_zero] at hpow
    exact zero_ne_one hpow
  have hd := ZMod.orderOf_dvd_card_sub_one hz0
  rw [hord] at hd
  have hq2 := hq.two_le
  have := Nat.le_of_dvd (by omega) hd
  omega

private theorem geom_gt_len {p r : ℕ} (hp : 2 < p) (hr : 2 < r) :
    r < ∑ i ∈ Finset.range r, p ^ i := by
  have h : ∑ i ∈ Finset.range r, (1 : ℕ) < ∑ i ∈ Finset.range r, p ^ i := by
    apply Finset.sum_lt_sum
    · intro i _
      exact Nat.one_le_pow _ _ (by omega)
    · exact ⟨1, Finset.mem_range.2 (by omega), by simp only [pow_one]; omega⟩
  simpa using h

private theorem geom_not_sq {p r : ℕ} (hp2 : 2 < p) (hr : r.Prime) (hr2 : 2 < r)
    (h : r ∣ ∑ i ∈ Finset.range r, p ^ i) :
    ¬ r ^ 2 ∣ ∑ i ∈ Finset.range r, p ^ i := by
  haveI := Fact.mk hr
  have hpow := geom_pow_eq_one (q := r) h
  have hz1 : (p : ZMod r) = 1 := by rw [← hpow, ZMod.pow_card]
  have hdvd : r ∣ p - 1 := by
    have : ((p - 1 : ℕ) : ZMod r) = 0 := by
      rw [Nat.cast_sub (by omega), hz1]
      simp
    exact (ZMod.natCast_eq_zero_iff _ _).1 this
  have hnp : ¬ r ∣ p := by
    intro hd
    have h1 : r ∣ p - (p - 1) := Nat.dvd_sub hd hdvd
    rw [show p - (p - 1) = 1 by omega] at h1
    exact hr.one_lt.ne' (Nat.dvd_one.mp h1)
  have hodd : Odd r := hr.odd_of_ne_two (by omega)
  have hlte := padicValNat.pow_sub_pow (p := r) (x := p) (y := 1) hodd (by omega)
    (by simpa using hdvd) hnp hr.ne_zero
  rw [one_pow, padicValNat_self] at hlte
  have hgeom := geom_sum_mul_of_one_le (show 1 ≤ p by omega) r
  have hS0 : (∑ i ∈ Finset.range r, p ^ i) ≠ 0 := by
    have := geom_gt_len hp2 hr2
    omega
  have hp1 : p - 1 ≠ 0 := by omega
  rw [← hgeom, padicValNat.mul hS0 hp1] at hlte
  have hv : padicValNat r (∑ i ∈ Finset.range r, p ^ i) = 1 := by omega
  have := pow_succ_padicValNat_not_dvd (p := r) hS0
  rw [hv] at this
  exact this

theorem OMA.solution : OMA.R_mse_3534503_R2.H1 := by
  intro p r hp hp2 hr hr2
  have hgt := geom_gt_len hp2 hr2
  by_cases hrS : r ∣ ∑ i ∈ Finset.range r, p ^ i
  · obtain ⟨m, hm⟩ := hrS
    have hm1 : m ≠ 1 := by
      rintro rfl
      omega
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd hm1
    have hqS : q ∣ ∑ i ∈ Finset.range r, p ^ i := by
      rw [hm]
      exact dvd_mul_of_dvd_right hqm r
    refine ⟨q, hq, hqS, geom_big hr hq hqS ?_⟩
    intro hqr
    rw [hqr] at hqm
    apply geom_not_sq hp2 hr hr2 ⟨m, hm⟩
    rw [hm, pow_two]
    exact mul_dvd_mul_left r hqm
  · obtain ⟨q, hq, hqS⟩ :=
      Nat.exists_prime_and_dvd (show (∑ i ∈ Finset.range r, p ^ i) ≠ 1 by omega)
    refine ⟨q, hq, hqS, geom_big hr hq hqS ?_⟩
    intro hqr
    rw [hqr] at hqS
    exact hrS hqS
