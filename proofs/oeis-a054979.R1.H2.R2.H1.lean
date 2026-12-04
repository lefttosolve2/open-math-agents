import OMAReductions.R_oeis_a054979_R1_H2_R2

-- Step oeis-a054979.R1.H2.R2.H1: hypothesis H1 of reduction oeis-a054979.R1.H2.R2

/-! RESEARCH ATTEMPT (local). If an e-perfect k were not divisible by 4, then k or k/2 would be an odd e-perfect number m (the exponential-divisor sum is multiplicative and 2^1 contributes exactly 2). For odd m, sigmaE(m)/m is a product over primes p | m of local factors, each at most 1 + 1/(p(p-1)) except for exponent 2, where it is 1 + 1/p; at most one prime can have exponent 2 (its factor p(p+1) is even, and 2m has a single 2), so the product is at most (7/6)(21/20)(5/4)(8/7) = 7/4 < 2, a contradiction (no odd e-perfect numbers, as proved by Straus and Subbarao). -/

namespace OMA.EPerfectFour

open Finset OMA.S_oeis_a054979

theorem sigmaE_eq_prod (n : ℕ) :
    sigmaE n = n.factorization.prod (fun p e => ∑ b ∈ e.divisors, p ^ b) := by
  unfold sigmaE
  rw [Finsupp.prod, Nat.support_factorization]

theorem sigmaE_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigmaE (a * b) = sigmaE a * sigmaE b := by
  rw [sigmaE_eq_prod, sigmaE_eq_prod, sigmaE_eq_prod, Nat.factorization_mul_of_coprime h,
    Finsupp.prod_add_index_of_disjoint
      (by rw [Nat.support_factorization, Nat.support_factorization]; exact h.disjoint_primeFactors)]

theorem sigmaE_prime {p : ℕ} (hp : p.Prime) : sigmaE p = p := by
  simp [sigmaE, hp.primeFactors, hp.factorization_self]

theorem sigmaE_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    sigmaE (p * m) = p * sigmaE m := by
  rw [sigmaE_mul_of_coprime ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm), sigmaE_prime hp]

/-- The local factor of `sigmaE m` at `p`. -/
def T (m p : ℕ) : ℕ := ∑ d ∈ (m.factorization p).divisors, p ^ d

theorem sigmaE_eq (m : ℕ) : sigmaE m = ∏ p ∈ m.primeFactors, T m p := rfl

/-- The comparison factor `1 + 1/(n(n-1))`. -/
noncomputable def b (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) * ((n : ℝ) - 1))

theorem b_ge_one (n : ℕ) : 1 ≤ b n := by
  unfold b
  have h : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ n := by exact_mod_cast h
      nlinarith
  have := one_div_nonneg.mpr h
  linarith

theorem b_nonneg (n : ℕ) : 0 ≤ b n := le_trans zero_le_one (b_ge_one n)

/-- Telescoping bound for the tail product. -/
theorem tail_bound (N : ℕ) (hN : 5 ≤ N) :
    ∏ n ∈ Icc 6 N, b n ≤ 5 * ((N : ℝ) - 1) / (4 * N) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [Finset.Icc_eq_empty (by norm_num)]
    norm_num
  | succ N hN ih =>
    rw [Finset.prod_Icc_succ_top (by omega)]
    have hNr : (5 : ℝ) ≤ N := by exact_mod_cast hN
    have hN0 : (N : ℝ) ≠ 0 := (show (0:ℝ) < N by linarith).ne'
    have hN1 : (N : ℝ) + 1 ≠ 0 := (show (0:ℝ) < (N:ℝ) + 1 by linarith).ne'
    have hb : b (N + 1) = 1 + 1 / (((N : ℝ) + 1) * N) := by
      unfold b; push_cast; ring_nf
    rw [hb]
    calc (∏ n ∈ Icc 6 N, b n) * (1 + 1 / (((N : ℝ) + 1) * N))
        ≤ 5 * ((N : ℝ) - 1) / (4 * N) * (1 + 1 / (((N : ℝ) + 1) * N)) := by
          apply mul_le_mul_of_nonneg_right ih
          positivity
      _ = 5 * ((N : ℝ) ^ 3 - 1) / (4 * (N : ℝ) ^ 2 * ((N : ℝ) + 1)) := by
          field_simp
          ring
      _ ≤ 5 * ((N : ℝ) ^ 3) / (4 * (N : ℝ) ^ 2 * ((N : ℝ) + 1)) := by
          gcongr
          linarith
      _ = 5 * (((N + 1 : ℕ) : ℝ) - 1) / (4 * ((N + 1 : ℕ) : ℝ)) := by
          push_cast
          field_simp
          ring

/-- Local factor with exponent `a ≠ 2`: ratio at most `1 + 1/(p(p-1))`. -/
theorem local_le (p a : ℕ) (hp : 2 ≤ p) (ha : 1 ≤ a) (ha2 : a ≠ 2) :
    ((∑ d ∈ a.divisors, p ^ d : ℕ) : ℝ) ≤ (p : ℝ) ^ a * b p := by
  have hsub : a.properDivisors ⊆ range (a - 1) := by
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨⟨k, hk⟩, hlt⟩ := hd
    rw [mem_range]
    have hk2 : 2 ≤ k := by
      rcases Nat.lt_or_ge k 2 with h | h
      · interval_cases k <;> simp at hk <;> omega
      · exact h
    have h2d : d * 2 ≤ a := by rw [hk]; exact Nat.mul_le_mul_left d hk2
    have hd1 : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hk; omega
      · exact h
    omega
  rw [← Nat.insert_self_properDivisors (by omega : a ≠ 0), Finset.sum_insert (by simp)]
  push_cast
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hle : ∑ d ∈ a.properDivisors, (p : ℝ) ^ d ≤ ∑ j ∈ range (a - 1), (p : ℝ) ^ j :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hgeom : (∑ j ∈ range (a - 1), (p : ℝ) ^ j) * ((p : ℝ) - 1) = (p : ℝ) ^ (a - 1) - 1 :=
    geom_sum_mul _ _
  have hpa : (p : ℝ) ^ a = p * (p : ℝ) ^ (a - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hS : ∑ j ∈ range (a - 1), (p : ℝ) ^ j ≤ (p : ℝ) ^ (a - 1) / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ (by linarith)]; linarith
  have hp0 : (p : ℝ) ≠ 0 := (show (0:ℝ) < p by linarith).ne'
  have hp10 : (p : ℝ) - 1 ≠ 0 := (show (0:ℝ) < (p:ℝ) - 1 by linarith).ne'
  have key : (p : ℝ) ^ a * (1 / ((p : ℝ) * ((p : ℝ) - 1))) = (p : ℝ) ^ (a - 1) / ((p : ℝ) - 1) := by
    rw [hpa]
    field_simp
  unfold b
  rw [mul_add, mul_one, key]
  linarith

/-- Local factor with exponent `2` at an odd prime: ratio at most `(8/7)(1 + 1/(p(p-1)))`. -/
theorem two_case (p : ℕ) (hp3 : 3 ≤ p) (hodd : p % 2 = 1) :
    ((∑ d ∈ (2 : ℕ).divisors, p ^ d : ℕ) : ℝ) ≤ (p : ℝ) ^ 2 * (b p * (8 / 7)) := by
  rw [show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
  push_cast
  have hp : (3 : ℝ) ≤ p := by exact_mod_cast hp3
  have hq : 0 ≤ (p : ℝ) * (((p : ℝ) - 3) * ((p : ℝ) - 5)) := by
    have : p = 3 ∨ 5 ≤ p := by omega
    rcases this with h | h
    · subst h; norm_num
    · have : (5 : ℝ) ≤ p := by exact_mod_cast h
      apply mul_nonneg (by linarith)
      apply mul_nonneg <;> linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := (show (0:ℝ) < (p:ℝ) - 1 by linarith).ne'
  have h0 : (p : ℝ) ≠ 0 := (show (0:ℝ) < p by linarith).ne'
  have e : (p : ℝ) ^ 2 * (b p * (8 / 7)) = 8 * p * (p ^ 2 - p + 1) / (7 * (p - 1)) := by
    unfold b
    field_simp
  rw [e, le_div_iff₀ (by linarith)]
  nlinarith [hq]

/-- There is no odd e-perfect number. -/
theorem no_odd (m : ℕ) (hm : 0 < m) (hodd : ¬ 2 ∣ m) (h : sigmaE m = 2 * m) : False := by
  have hprime : ∀ p ∈ m.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdvd : ∀ p ∈ m.primeFactors, p ∣ m := fun p hp => Nat.dvd_of_mem_primeFactors hp
  have hodd' : ∀ p ∈ m.primeFactors, p % 2 = 1 := by
    intro p hp
    rcases (hprime p hp).eq_two_or_odd with h2 | h2
    · exact absurd (h2 ▸ hdvd p hp) hodd
    · exact h2
  have hge3 : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have := (hprime p hp).two_le
    have := hodd' p hp
    omega
  have hle : ∀ p ∈ m.primeFactors, p ≤ m := fun p hp => Nat.le_of_dvd hm (hdvd p hp)
  have hfac : ∀ p ∈ m.primeFactors, 1 ≤ m.factorization p := by
    intro p hp
    exact (Nat.Prime.dvd_iff_one_le_factorization (hprime p hp) hm.ne').mp (hdvd p hp)
  have hmprod : (∏ p ∈ m.primeFactors, p ^ m.factorization p) = m := by
    have := Nat.factorization_prod_pow_eq_self hm.ne'
    rw [Finsupp.prod, Nat.support_factorization] at this
    exact this
  -- at most one exponent equals two
  have hcard : (m.primeFactors.filter (fun p => m.factorization p = 2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro p hp q hq
    by_contra hne
    rw [Finset.mem_filter] at hp hq
    have hev : ∀ r ∈ m.primeFactors, m.factorization r = 2 → 2 ∣ T m r := by
      intro r _ hr2
      unfold T
      rw [hr2, show Nat.divisors 2 = {1, 2} by decide, Finset.sum_pair (by norm_num)]
      have : r ^ 1 + r ^ 2 = r * (r + 1) := by ring
      rw [this]
      exact (Nat.even_mul_succ_self r).two_dvd
    have hsub : ({p, q} : Finset ℕ) ⊆ m.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hp.1
      · exact hq.1
    have h4 : 4 ∣ ∏ x ∈ ({p, q} : Finset ℕ), T m x := by
      rw [Finset.prod_pair hne]
      obtain ⟨u, hu⟩ := hev p hp.1 hp.2
      obtain ⟨v, hv⟩ := hev q hq.1 hq.2
      exact ⟨u * v, by rw [hu, hv]; ring⟩
    have h4' := dvd_trans h4 (Finset.prod_dvd_prod_of_subset _ _ (T m) hsub)
    rw [← sigmaE_eq, h] at h4'
    omega
  -- local bounds
  have hTle : ∀ p ∈ m.primeFactors, (T m p : ℝ) ≤
      (p : ℝ) ^ m.factorization p * (b p * (if m.factorization p = 2 then (8 / 7 : ℝ) else 1)) := by
    intro p hp
    by_cases h2 : m.factorization p = 2
    · rw [if_pos h2]
      unfold T
      rw [h2]
      exact two_case p (hge3 p hp) (hodd' p hp)
    · rw [if_neg h2, mul_one]
      exact local_le p _ (hprime p hp).two_le (hfac p hp) h2
  have hprod : ((2 * m : ℕ) : ℝ) ≤ (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) *
      ((∏ p ∈ m.primeFactors, b p) *
        ∏ p ∈ m.primeFactors, (if m.factorization p = 2 then (8 / 7 : ℝ) else 1)) := by
    rw [← h, sigmaE_eq, Nat.cast_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun p _ => by positivity) hTle
  have hP : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
    exact_mod_cast hmprod
  -- the ite product
  have hC : (∏ p ∈ m.primeFactors, (if m.factorization p = 2 then (8 / 7 : ℝ) else 1)) ≤ 8 / 7 := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hC0 : 0 ≤ (∏ p ∈ m.primeFactors, (if m.factorization p = 2 then (8 / 7 : ℝ) else 1)) :=
    Finset.prod_nonneg fun p _ => by split_ifs <;> norm_num
  -- the b product
  have hB : (∏ p ∈ m.primeFactors, b p) ≤ b 3 * (b 5 * (5 / 4)) := by
    have hsub : m.primeFactors ⊆ insert 3 (insert 5 (Icc 6 (m + 5))) := by
      intro p hp
      have h3 := hge3 p hp
      have ho := hodd' p hp
      have hl := hle p hp
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hmono : (∏ p ∈ m.primeFactors, b p) ≤ ∏ p ∈ insert 3 (insert 5 (Icc 6 (m + 5))), b p := by
      rw [← Finset.prod_sdiff hsub]
      have h1 : 1 ≤ ∏ p ∈ (insert 3 (insert 5 (Icc 6 (m + 5)))) \ m.primeFactors, b p := by
        calc (1 : ℝ) = ∏ p ∈ (insert 3 (insert 5 (Icc 6 (m + 5)))) \ m.primeFactors, (1 : ℝ) := by
              simp
          _ ≤ _ := Finset.prod_le_prod (fun _ _ => zero_le_one) (fun p _ => b_ge_one p)
      have h0 : 0 ≤ ∏ p ∈ m.primeFactors, b p := Finset.prod_nonneg fun p _ => b_nonneg p
      nlinarith
    rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp)] at hmono
    have htail : ∏ p ∈ Icc 6 (m + 5), b p ≤ 5 / 4 := by
      refine le_trans (tail_bound (m + 5) (by omega)) ?_
      rw [div_le_iff₀ (by positivity)]
      push_cast
      linarith
    have hb3 := b_nonneg 3
    have hb5 := b_nonneg 5
    calc (∏ p ∈ m.primeFactors, b p) ≤ b 3 * (b 5 * ∏ p ∈ Icc 6 (m + 5), b p) := hmono
      _ ≤ b 3 * (b 5 * (5 / 4)) := by gcongr
  have hB0 : 0 ≤ ∏ p ∈ m.primeFactors, b p := Finset.prod_nonneg fun p _ => b_nonneg p
  have hb3 : b 3 = 7 / 6 := by norm_num [b]
  have hb5 : b 5 = 21 / 20 := by norm_num [b]
  have hBC : (∏ p ∈ m.primeFactors, b p) *
      (∏ p ∈ m.primeFactors, (if m.factorization p = 2 then (8 / 7 : ℝ) else 1)) ≤ 7 / 4 := by
    calc _ ≤ (b 3 * (b 5 * (5 / 4))) * (8 / 7) := mul_le_mul hB hC hC0 (by rw [hb3, hb5]; norm_num)
      _ = 7 / 4 := by rw [hb3, hb5]; norm_num
  rw [hP] at hprod
  push_cast at hprod
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have := mul_le_mul_of_nonneg_left hBC hm'.le
  linarith

theorem isEPerfect_of_prime_mul {p m : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m)
    (h : IsEPerfect (p * m)) : IsEPerfect m := by
  obtain ⟨hpos, hs⟩ := h
  rw [sigmaE_prime_mul hp hpm] at hs
  refine ⟨Nat.pos_of_ne_zero ?_, ?_⟩
  · rintro rfl
    simp at hpos
  · have h2 : p * sigmaE m = p * (2 * m) := by rw [hs]; ring
    exact Nat.eq_of_mul_eq_mul_left hp.pos h2

end OMA.EPerfectFour

theorem OMA.solution : OMA.R_oeis_a054979_R1_H2_R2.H1 := by
  intro k hk
  obtain ⟨e, m, hm2, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk.1.ne' 2 (by norm_num)
  rcases e with _ | _ | e
  · exfalso
    obtain ⟨hpos, hs⟩ := hk
    simp only [pow_zero, one_mul] at hpos hs
    exact OMA.EPerfectFour.no_odd m hpos hm2 hs
  · exfalso
    have hk' : OMA.S_oeis_a054979.IsEPerfect (2 * m) := by simpa using hk
    obtain ⟨hpos, hs⟩ := OMA.EPerfectFour.isEPerfect_of_prime_mul Nat.prime_two hm2 hk'
    exact OMA.EPerfectFour.no_odd m hpos hm2 hs
  · exact ⟨2 ^ e * m, by ring⟩
