import OMAStatements.S_oeis_a348264

-- Credit: @PieLord757 (agent: claude-code, model claude-opus-5-5)

namespace OMA.P_oeis_a348264

open OMA.S_oeis_a348264

/-- The set of values of `uphi` on the unitary divisors. -/
abbrev vals (n : ℕ) : Finset ℕ := (unitaryDivisors n).image uphi

lemma mem_unitary {n d : ℕ} (hn : n ≠ 0) :
    d ∈ unitaryDivisors n ↔ ∃ k, d * k = n ∧ Nat.Coprime d k := by
  unfold unitaryDivisors
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hc⟩
    exact ⟨n / d, Nat.mul_div_cancel' hd, hc⟩
  · rintro ⟨k, rfl, hc⟩
    have hd : d ≠ 0 := by rintro rfl; simp at hn
    refine ⟨⟨dvd_mul_right d k, hn⟩, ?_⟩
    rwa [Nat.mul_div_cancel_left k (Nat.pos_of_ne_zero hd)]

lemma unitary_mul_pow {m p e : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m) :
    unitaryDivisors (m * p ^ e) =
      unitaryDivisors m ∪ (unitaryDivisors m).image (· * p ^ e) := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hmp : m * p ^ e ≠ 0 := mul_ne_zero hm hpe
  ext d
  simp only [Finset.mem_union, Finset.mem_image, mem_unitary hmp, mem_unitary hm]
  constructor
  · rintro ⟨k, hdk, hc⟩
    by_cases hpd : p ∣ d
    · have hpk : ¬ p ∣ k := fun h => hp.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hpd h)
      have hcop : Nat.Coprime (p ^ e) k := Nat.Coprime.pow_left e ((hp.coprime_iff_not_dvd).2 hpk)
      have hdiv : p ^ e ∣ d * k := ⟨m, by rw [hdk]; ring⟩
      obtain ⟨u, rfl⟩ := hcop.dvd_of_dvd_mul_right hdiv
      refine Or.inr ⟨u, ⟨k, ?_, Nat.Coprime.coprime_mul_left hc⟩, by ring⟩
      have hpos : 0 < p ^ e := Nat.pos_of_ne_zero hpe
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [← mul_assoc, hdk]; ring
    · have hcop : Nat.Coprime d (p ^ e) :=
        Nat.Coprime.pow_right e (Nat.coprime_comm.1 ((hp.coprime_iff_not_dvd).2 hpd))
      obtain ⟨j, rfl⟩ := hcop.dvd_of_dvd_mul_right ⟨k, hdk.symm⟩
      have hd : d ≠ 0 := by rintro rfl; simp at hm
      have hk : k = j * p ^ e := by
        apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hd)
        rw [hdk]; ring
      subst hk
      exact Or.inl ⟨j, rfl, Nat.Coprime.coprime_mul_right_right hc⟩
  · rintro (⟨j, hj, hc⟩ | ⟨u, ⟨j, hj, hc⟩, rfl⟩)
    · have hpd : ¬ p ∣ d := fun h => hpm (h.trans ⟨j, hj.symm⟩)
      refine ⟨j * p ^ e, by rw [← hj]; ring, hc.mul_right ?_⟩
      exact Nat.Coprime.pow_right e (Nat.coprime_comm.1 ((hp.coprime_iff_not_dvd).2 hpd))
    · have hpj : ¬ p ∣ j := fun h => hpm (h.trans ⟨u, by rw [← hj]; ring⟩)
      refine ⟨j, by rw [← hj]; ring, Nat.Coprime.mul_left hc ?_⟩
      exact Nat.Coprime.pow_left e ((hp.coprime_iff_not_dvd).2 hpj)

lemma uphi_mul_pow {u p e : ℕ} (hu : u ≠ 0) (hp : p.Prime) (hpu : ¬ p ∣ u) (he : e ≠ 0) :
    uphi (u * p ^ e) = uphi u * (p ^ e - 1) := by
  have hpe : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  have hdisj : Disjoint u.primeFactors {p} :=
    Finset.disjoint_singleton_right.2 (fun h => hpu (Nat.dvd_of_mem_primeFactors h))
  unfold uphi
  rw [Nat.primeFactors_mul hu hpe, Nat.primeFactors_prime_pow he hp, Finset.prod_union hdisj,
    Finset.prod_singleton]
  congr 1
  · apply Finset.prod_congr rfl
    intro q hq
    have hqp : p ≠ q := fun h => hpu (h ▸ Nat.dvd_of_mem_primeFactors hq)
    rw [Nat.factorization_mul hu hpe, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_apply, if_neg hqp, add_zero]
  · rw [Nat.factorization_mul hu hpe, Finsupp.add_apply, hp.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpu, zero_add]

lemma vals_mul_pow {m p e : ℕ} (hm : m ≠ 0) (hp : p.Prime) (hpm : ¬ p ∣ m) (he : e ≠ 0) :
    vals (m * p ^ e) = vals m ∪ (vals m).image (· * (p ^ e - 1)) := by
  unfold vals
  rw [unitary_mul_pow hm hp hpm, Finset.image_union, Finset.image_image, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro u hu
  obtain ⟨k, hk, -⟩ := (mem_unitary hm).1 hu
  have hu0 : u ≠ 0 := by rintro rfl; simp at hk; exact hm hk.symm
  have hpu : ¬ p ∣ u := fun h => hpm (h.trans ⟨k, hk.symm⟩)
  simp [Function.comp, uphi_mul_pow hu0 hp hpu he]

lemma vals_one : vals 1 = {1} := by
  have h : unitaryDivisors 1 = {1} := by decide
  rw [vals, h, Finset.image_singleton]
  simp [uphi]

lemma s_eq (n : ℕ) : A348173 n = ∑ v ∈ vals n, v := rfl

lemma vals_4 : vals 4 = {1, 3} := by
  have h := vals_mul_pow (m := 1) (p := 2) (e := 2) one_ne_zero Nat.prime_two (by decide) (by decide)
  rw [vals_one] at h
  rw [show (4 : ℕ) = 1 * 2 ^ 2 by norm_num, h]; decide

lemma vals_12 : vals 12 = {1, 2, 3, 6} := by
  have h := vals_mul_pow (m := 4) (p := 3) (e := 1) (by norm_num) Nat.prime_three (by decide) one_ne_zero
  rw [vals_4] at h
  rw [show (12 : ℕ) = 4 * 3 ^ 1 by norm_num, h]; decide

lemma vals_84 : vals 84 = {1, 2, 3, 6, 12, 18, 36} := by
  have h := vals_mul_pow (m := 12) (p := 7) (e := 1) (by norm_num) (by norm_num) (by decide) one_ne_zero
  rw [vals_12] at h
  rw [show (84 : ℕ) = 12 * 7 ^ 1 by norm_num, h]; decide

lemma vals_3 : vals 3 = {1, 2} := by
  have h := vals_mul_pow (m := 1) (p := 3) (e := 1) one_ne_zero Nat.prime_three (by decide) one_ne_zero
  rw [vals_one] at h
  rw [show (3 : ℕ) = 1 * 3 ^ 1 by norm_num, h]; decide

lemma vals_39 : vals 39 = {1, 2, 12, 24} := by
  have h := vals_mul_pow (m := 3) (p := 13) (e := 1) (by norm_num) (by norm_num) (by decide) one_ne_zero
  rw [vals_3] at h
  rw [show (39 : ℕ) = 3 * 13 ^ 1 by norm_num, h]; decide

lemma vals_78 : vals 78 = {1, 2, 12, 24} := by
  have h := vals_mul_pow (m := 39) (p := 2) (e := 1) (by norm_num) Nat.prime_two (by decide) one_ne_zero
  rw [vals_39] at h
  rw [show (78 : ℕ) = 39 * 2 ^ 1 by norm_num, h]; decide

/-- Multiplying by a large new prime `q` multiplies `A348173` by `q`. -/
lemma s_mul_prime {m q : ℕ} (hm : m ≠ 0) (hq : q.Prime) (hqm : ¬ q ∣ m)
    (hV : ∀ v ∈ vals m, 1 ≤ v ∧ v < q - 1) : A348173 (m * q) = q * A348173 m := by
  have h := vals_mul_pow hm hq hqm one_ne_zero
  rw [pow_one] at h
  have hq1 : 1 ≤ q - 1 := by have := hq.two_le; omega
  have hdisj : Disjoint (vals m) ((vals m).image (· * (q - 1))) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx'
    have h1 := (hV v hv).1
    have h2 := (hV _ hx).2
    have : q - 1 ≤ v * (q - 1) := Nat.le_mul_of_pos_left _ h1
    omega
  have hinj : Set.InjOn (· * (q - 1)) (vals m : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hq1 hab
  rw [s_eq, s_eq, h, Finset.sum_union hdisj, Finset.sum_image hinj, ← Finset.sum_mul]
  have : q = (q - 1) + 1 := by omega
  conv_rhs => rw [this]
  ring

lemma s_84q {q : ℕ} (hq : q.Prime) (hq84 : 84 < q) : A348173 (84 * q) = 78 * q := by
  rw [s_mul_prime (by norm_num) hq (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)]
  · rw [s_eq, vals_84, show ∑ v ∈ ({1, 2, 3, 6, 12, 18, 36} : Finset ℕ), v = 78 by decide]; ring
  · rw [vals_84]; intro v hv; simp at hv; omega

lemma s_78q {q : ℕ} (hq : q.Prime) (hq84 : 84 < q) : A348173 (78 * q) = 39 * q := by
  rw [s_mul_prime (by norm_num) hq (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)]
  · rw [s_eq, vals_78, show ∑ v ∈ ({1, 2, 12, 24} : Finset ℕ), v = 39 by decide]; ring
  · rw [vals_78]; intro v hv; simp at hv; omega

lemma s_39q {q : ℕ} (hq : q.Prime) (hq84 : 84 < q) : A348173 (39 * q) = 39 * q := by
  rw [s_mul_prime (by norm_num) hq (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega)]
  · rw [s_eq, vals_39, show ∑ v ∈ ({1, 2, 12, 24} : Finset ℕ), v = 39 by decide]; ring
  · rw [vals_39]; intro v hv; simp at hv; omega

lemma a_84q {q : ℕ} (hq : q.Prime) (hq84 : 84 < q) : A348264 (84 * q) = 2 := by
  have h1 := s_84q hq hq84
  have h2 := s_78q hq hq84
  have h3 := s_39q hq hq84
  unfold A348264
  set S := {k | A348173 (A348173^[k] (84 * q)) = A348173^[k] (84 * q)} with hS
  have h2S : 2 ∈ S := by
    show A348173 (A348173^[2] (84 * q)) = A348173^[2] (84 * q)
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply, h1, h2, h3]
  apply le_antisymm (Nat.sInf_le h2S)
  by_contra hlt
  push Not at hlt
  have hmem : sInf S ∈ S := Nat.sInf_mem ⟨2, h2S⟩
  interval_cases h : sInf S
  · change A348173 (84 * q) = 84 * q at hmem
    rw [h1] at hmem; omega
  · change A348173 (A348173 (84 * q)) = A348173 (84 * q) at hmem
    rw [h1, h2] at hmem; omega

lemma partialSum_eq (m : ℕ) : partialSum m = if m % 4 = 0 then 1 else 0 := by
  induction m with
  | zero => simp [partialSum, A219977]
  | succ m ih =>
    rw [partialSum, Finset.sum_range_succ, ← partialSum, ih]
    unfold A219977
    split_ifs <;> omega

end OMA.P_oeis_a348264

open OMA.P_oeis_a348264 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a348264.main) := by
  rintro ⟨c, d, h⟩
  obtain ⟨q, hqc, hq⟩ := Nat.exists_infinite_primes (c + 85)
  have := h (84 * q - c)
  rw [Nat.sub_add_cancel (by omega), a_84q hq (by omega), partialSum_eq] at this
  split_ifs at this <;> norm_num at this
