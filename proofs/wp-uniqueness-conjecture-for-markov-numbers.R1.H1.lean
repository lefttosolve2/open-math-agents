import OMAReductions.R_wp_uniqueness_conjecture_for_markov_numbers_R1

theorem L1 : ∀ (c : ℕ), 0 < c → Odd c → c.primeFactors.card = 1 → ∃ (p k : ℕ), p.Prime ∧ p ≠ 2 ∧ p ∣ c ∧ c = p ^ k := by
  intro c hc hodd hcard
  have hc0 : c ≠ 0 := ne_of_gt hc
  obtain ⟨p, hs⟩ := Finset.card_eq_one.mp hcard
  have hmem : p ∈ c.primeFactors := by simp [hs]
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hmem
  have hpc : p ∣ c := Nat.dvd_of_mem_primeFactors hmem
  have hp2 : p ≠ 2 := by
    intro he
    have hd : 2 ∣ c := he ▸ hpc
    have hz := Nat.mod_eq_zero_of_dvd hd
    have ho := Nat.odd_iff.mp hodd
    omega
  have hex : ∃ m : ℕ, p ^ c.factorization p * m = c ∧ ¬ p ∣ m :=
    ⟨_, Nat.ordProj_mul_ordCompl_eq_self c p, Nat.not_dvd_ordCompl hp hc0⟩
  obtain ⟨m, hm, hnot⟩ := hex
  have hmd : m ∣ c := ⟨p ^ c.factorization p, by rw [Nat.mul_comm, hm]⟩
  have hm1 : m = 1 := by
    by_contra hne
    have hqm : m.minFac ∣ m := Nat.minFac_dvd m
    have hqmem : m.minFac ∈ c.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hne, hqm.trans hmd, hc0⟩
    have hqp : m.minFac = p := by simpa [hs] using hqmem
    exact hnot (hqp ▸ hqm)
  exact ⟨p, c.factorization p, hp, hp2, hpc, by simpa [hm1] using hm.symm⟩

theorem L2 : ∀ (a b c a' b' : ℕ), OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a b c → OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a' b' c → ((a : ℤ) * (b' : ℤ) - (a' : ℤ) * (b : ℤ)) * ((a : ℤ) * (a' : ℤ) - (b : ℤ) * (b' : ℤ)) = (c : ℤ)^2 * ((a : ℤ) * (b : ℤ) - (a' : ℤ) * (b' : ℤ)) := by
  intro a b c a' b' h h'
  obtain ⟨_, _, _, heq⟩ := h
  obtain ⟨_, _, _, heq'⟩ := h'
  have hz : (a : ℤ)^2 + (b : ℤ)^2 + (c : ℤ)^2 =
      3 * (a : ℤ) * (b : ℤ) * (c : ℤ) := by
    exact_mod_cast heq
  have hz' : (a' : ℤ)^2 + (b' : ℤ)^2 + (c : ℤ)^2 =
      3 * (a' : ℤ) * (b' : ℤ) * (c : ℤ) := by
    exact_mod_cast heq'
  have hs : (a : ℤ)^2 + (b : ℤ)^2 =
      3 * (a : ℤ) * (b : ℤ) * (c : ℤ) - (c : ℤ)^2 := by
    linarith only [hz]
  have hs' : (a' : ℤ)^2 + (b' : ℤ)^2 =
      3 * (a' : ℤ) * (b' : ℤ) * (c : ℤ) - (c : ℤ)^2 := by
    linarith only [hz']
  calc
    ((a : ℤ) * (b' : ℤ) - (a' : ℤ) * (b : ℤ)) *
        ((a : ℤ) * (a' : ℤ) - (b : ℤ) * (b' : ℤ)) =
      (a' : ℤ) * (b' : ℤ) * ((a : ℤ)^2 + (b : ℤ)^2) -
        (a : ℤ) * (b : ℤ) * ((a' : ℤ)^2 + (b' : ℤ)^2) := by ring
    _ = (c : ℤ)^2 * ((a : ℤ) * (b : ℤ) - (a' : ℤ) * (b' : ℤ)) := by
      rw [hs, hs']
      ring

theorem L3 : ∀ (a b c a' b' p : ℕ), OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a b c → OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a' b' c → p.Prime → p ≠ 2 → p ∣ c → (¬ ((p : ℤ) ∣ (a : ℤ) * (b' : ℤ) - (a' : ℤ) * (b : ℤ))) ∨ (¬ ((p : ℤ) ∣ (a : ℤ) * (a' : ℤ) - (b : ℤ) * (b' : ℤ))) := by
  intro a b c a' b' p ht ht' hp hp2 hpc
  letI : Fact p.Prime := ⟨hp⟩
  have hc0 : (c : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff c p).mpr hpc
  have hp0 : (p : ZMod p) = 0 :=
    (ZMod.natCast_eq_zero_iff p p).mpr dvd_rfl
  have cast_ne_zero {x : ℕ} (hx : x.Coprime c) : (x : ZMod p) ≠ 0 := by
    intro hx0
    have hd : p ∣ x.gcd c :=
      Nat.dvd_gcd ((ZMod.natCast_eq_zero_iff x p).mp hx0) hpc
    rw [Nat.coprime_iff_gcd_eq_one.mp hx] at hd
    exact hp.not_dvd_one hd
  have hb0 : (b : ZMod p) ≠ 0 :=
    cast_ne_zero
      (OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht).2.1
  have hb'0 : (b' : ZMod p) ≠ 0 :=
    cast_ne_zero
      (OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht').2.1
  have h20 : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 :=
      (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    exact hp2 (le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  by_cases hDdiv : (p : ℤ) ∣ (a : ℤ) * (b' : ℤ) - (a' : ℤ) * (b : ℤ)
  · right
    intro hEdiv
    obtain ⟨d, hd⟩ := hDdiv
    obtain ⟨e, he⟩ := hEdiv
    have hD : (a : ZMod p) * (b' : ZMod p) -
        (a' : ZMod p) * (b : ZMod p) = 0 := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) hd
      push_cast at h
      simpa [hp0] using h
    have hE : (a : ZMod p) * (a' : ZMod p) -
        (b : ZMod p) * (b' : ZMod p) = 0 := by
      have h := congrArg (fun z : ℤ => (z : ZMod p)) he
      push_cast at h
      simpa [hp0] using h
    obtain ⟨_, _, _, hmarkov⟩ := ht'
    have hsq : (a' : ZMod p) ^ 2 + (b' : ZMod p) ^ 2 = 0 := by
      have h := congrArg (fun n : ℕ => (n : ZMod p)) hmarkov
      push_cast at h
      simpa [hc0] using h
    have hdiff : (b : ZMod p) * ((a' : ZMod p) ^ 2 - (b' : ZMod p) ^ 2) = 0 := by
      linear_combination (b' : ZMod p) * hE - (a' : ZMod p) * hD
    have hz : (2 : ZMod p) * (b : ZMod p) * (b' : ZMod p) ^ 2 = 0 := by
      linear_combination (b : ZMod p) * hsq - hdiff
    exact (mul_ne_zero (mul_ne_zero h20 hb0) (pow_ne_zero 2 hb'0)) hz
  · exact Or.inl hDdiv

theorem L4 : ∀ (p n : ℕ) (x y : ℤ), p.Prime → (¬ ((p : ℤ) ∣ x)) → (p : ℤ)^n ∣ x * y → (p : ℤ)^n ∣ y := by
  intro p n x y hp hx
  have hpZ : Prime (p : ℤ) :=
    Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  have hp0 : (p : ℤ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  induction n generalizing y with
  | zero => simp
  | succ n ih =>
    intro h
    have hd : (p : ℤ) ∣ (p : ℤ) ^ n.succ := by
      exact ⟨(p : ℤ) ^ n, by rw [pow_succ, mul_comm]⟩
    have hxy : (p : ℤ) ∣ x * y := hd.trans h
    have hy : (p : ℤ) ∣ y := (hpZ.dvd_mul.mp hxy).resolve_left hx
    obtain ⟨z, rfl⟩ := hy
    obtain ⟨w, hw⟩ := h
    rw [pow_succ] at hw
    have he : (x * z - (p : ℤ) ^ n * w) * (p : ℤ) = 0 := by
      linear_combination hw
    have hz : (p : ℤ) ^ n ∣ x * z :=
      ⟨w, sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hp0)⟩
    obtain ⟨t, ht⟩ := ih z hz
    refine ⟨t, ?_⟩
    rw [pow_succ, ht]
    ring

theorem L5 : ∀ (c x y u v : ℕ), 0 < c → x < c → y < c → u < c → v < c → ((c : ℤ)^2 ∣ (x : ℤ) * (y : ℤ) - (u : ℤ) * (v : ℤ)) → x * y = u * v := by
  intro c x y u v hc hx hy hu hv hd
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have hx' : (x : ℤ) < c := by exact_mod_cast hx
  have hy' : (y : ℤ) < c := by exact_mod_cast hy
  have hu' : (u : ℤ) < c := by exact_mod_cast hu
  have hv' : (v : ℤ) < c := by exact_mod_cast hv
  have hx0 : (0 : ℤ) ≤ x := by exact_mod_cast (Nat.zero_le x)
  have hy0 : (0 : ℤ) ≤ y := by exact_mod_cast (Nat.zero_le y)
  have hu0 : (0 : ℤ) ≤ u := by exact_mod_cast (Nat.zero_le u)
  have hv0 : (0 : ℤ) ≤ v := by exact_mod_cast (Nat.zero_le v)
  have hxy0 : 0 ≤ (x : ℤ) * (y : ℤ) := mul_nonneg hx0 hy0
  have huv0 : 0 ≤ (u : ℤ) * (v : ℤ) := mul_nonneg hu0 hv0
  have hxy : (x : ℤ) * (y : ℤ) < (c : ℤ)^2 := by
    rw [pow_two]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hx'.le hy0)
      (mul_lt_mul_of_pos_left hy' hc')
  have huv : (u : ℤ) * (v : ℤ) < (c : ℤ)^2 := by
    rw [pow_two]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hu'.le hv0)
      (mul_lt_mul_of_pos_left hv' hc')
  have hlo : -((c : ℤ)^2) < (x : ℤ) * (y : ℤ) - (u : ℤ) * (v : ℤ) := by
    linarith only [hxy0, huv]
  have hhi : (x : ℤ) * (y : ℤ) - (u : ℤ) * (v : ℤ) < (c : ℤ)^2 := by
    linarith only [hxy, huv0]
  obtain ⟨k, hk⟩ := hd
  have hsq : 0 ≤ (c : ℤ)^2 := sq_nonneg (c : ℤ)
  have hk0 : k = 0 := by
    by_contra hne
    by_cases hpos : 1 ≤ k
    · have hm := mul_le_mul_of_nonneg_left hpos hsq
      rw [mul_one, ← hk] at hm
      exact (not_le_of_gt hhi) hm
    · have hneg : k ≤ -1 := by omega
      have hm := mul_le_mul_of_nonneg_left hneg hsq
      rw [mul_neg, mul_one, ← hk] at hm
      exact (not_le_of_gt hlo) hm
  have heq : (x : ℤ) * (y : ℤ) = (u : ℤ) * (v : ℤ) :=
    sub_eq_zero.mp (by simpa [hk0] using hk)
  exact_mod_cast heq

theorem L6 : ∀ (x y u v : ℕ), 0 < x → x.Coprime y → u.Coprime v → x * v = u * y → x = u ∧ y = v := by
  intro x y u v hx hxy huv h
  have hxprod : x ∣ u * y := by
    rw [← h]
    exact ⟨v, rfl⟩
  have huprod : u ∣ x * v := by
    rw [h]
    exact ⟨y, rfl⟩
  have hxu : x ∣ u := by
    first
    | exact hxy.dvd_of_dvd_mul_left hxprod
    | exact hxy.dvd_of_dvd_mul_right hxprod
  have hux : u ∣ x := by
    first
    | exact huv.dvd_of_dvd_mul_left huprod
    | exact huv.dvd_of_dvd_mul_right huprod
  have heq : x = u := Nat.dvd_antisymm hxu hux
  subst u
  exact ⟨rfl, mul_left_cancel₀ (Nat.ne_of_gt hx) h.symm⟩

theorem L7 : ∀ (a b c a' b' : ℕ), OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a b c → OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple a' b' c → Odd c → c.primeFactors.card = 1 → a = a' ∧ b = b' := by
  intro a b c a' b' ht ht' hodd hcard
  have ht₀ := ht
  have ht₀' := ht'
  rcases ht₀ with ⟨ha, hab, hbc, _⟩
  rcases ht₀' with ⟨_, hab', _, _⟩
  have hc : 0 < c := by omega
  obtain ⟨p, k, hp, hp2, hpc, hck⟩ := L1 c hc hodd hcard
  have hc2 : 2 ≤ c := hp.two_le.trans (Nat.le_of_dvd hc hpc)
  have hcmod : c % 2 = 1 := Nat.odd_iff.mp hodd
  have hcgt : 2 < c := by omega
  have hstrict : ∀ {x y : ℕ},
      OMA.S_wp_uniqueness_conjecture_for_markov_numbers.IsNormalizedMarkovTriple x y c →
      y < c := by
    intro x y h
    first
    | exact (OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_lt_of_gt_two h hcgt).2
    | exact OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_lt_of_gt_two h hcgt
    | rcases h with ⟨hx, hxy, hyc, heq⟩
      by_contra hn
      have hy : y = c := by omega
      subst y
      have hxsq : x * x ≤ c * c := Nat.mul_le_mul hxy hxy
      have hcsq : 4 ≤ c * c := Nat.mul_le_mul hc2 hc2
      have hx1 : x = 1 := by
        by_contra hne
        have hx2 : 2 ≤ x := by omega
        have hm : 3 * 2 * c * c ≤ 3 * x * c * c :=
          Nat.mul_le_mul_right c (Nat.mul_le_mul_right c (Nat.mul_le_mul_left 3 hx2))
        nlinarith only [heq, hxsq, hcsq, hm]
      subst x
      nlinarith only [heq, hcsq]
  have hblt : b < c := hstrict ht
  have hblt' : b' < c := hstrict ht'
  have halt : a < c := lt_of_le_of_lt hab hblt
  have halt' : a' < c := lt_of_le_of_lt hab' hblt'
  have hcop := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht
  have hcop' := OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.markov_coprime ht'
  let D : ℤ := (a : ℤ) * (b' : ℤ) - (a' : ℤ) * (b : ℤ)
  let E : ℤ := (a : ℤ) * (a' : ℤ) - (b : ℤ) * (b' : ℤ)
  have hDE : (c : ℤ) ^ 2 ∣ D * E :=
    ⟨(a : ℤ) * (b : ℤ) - (a' : ℤ) * (b' : ℤ), L2 a b c a' b' ht ht'⟩
  have hpow : (c : ℤ) ^ 2 = (p : ℤ) ^ (k + k) := by
    rw [hck, Nat.cast_pow, pow_two, pow_add]
  have hpDE : (p : ℤ) ^ (k + k) ∣ D * E := by
    rw [← hpow]
    exact hDE
  rcases L3 a b c a' b' p ht ht' hp hp2 hpc with hD | hE
  · have hEdvd : (c : ℤ) ^ 2 ∣ E := by
      rw [hpow]
      exact L4 p (k + k) D E hp hD hpDE
    have hprod : a * a' = b * b' :=
      L5 c a a' b b' hc halt halt' hblt hblt' hEdvd
    obtain ⟨hs, hs'⟩ :=
      L6 a b b' a' ha hcop.1 hcop'.1.symm (hprod.trans (Nat.mul_comm b b'))
    constructor <;> omega
  · have hpED : (p : ℤ) ^ (k + k) ∣ E * D := by
      rw [mul_comm E D]
      exact hpDE
    have hDdvd : (c : ℤ) ^ 2 ∣ D := by
      rw [hpow]
      exact L4 p (k + k) E D hp hE hpED
    have hprod : a * b' = a' * b :=
      L5 c a b' a' b hc halt hblt' halt' hblt hDdvd
    exact L6 a b a' b' ha hcop.1 hcop'.1 hprod

theorem OMA.solution : OMA.R_wp_uniqueness_conjecture_for_markov_numbers_R1.H1 := by
  exact L7
