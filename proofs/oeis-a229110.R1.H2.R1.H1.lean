import OMAReductions.R_oeis_a229110_R1_H2_R1

-- Step oeis-a229110.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a229110.R1.H2.R1
-- Credit: @Mortis77
-- H1 := ∀ n k : ℕ, Odd n → 3 ≤ k → (IsSquare n ↔ Even k) →   OMA.S_oeis_a229110.sigmaFun n ≠ k * n

abbrev sigmaFun := OMA.S_oeis_a229110.sigmaFun

lemma sigma_eq_sum_divisors {n : ℕ} (hn : n ≠ 0) :
    sigmaFun n = ∑ d ∈ n.divisors, d := by
  unfold sigmaFun OMA.S_oeis_a229110.sigmaFun
  apply Finset.sum_congr
  · ext d
    simp only [Finset.mem_filter, Finset.mem_Icc]
    rw [Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, hdn⟩, hmod⟩
      exact ⟨Nat.dvd_of_mod_eq_zero hmod, hn⟩
    · rintro ⟨hdvd, _⟩
      exact ⟨⟨Nat.succ_le_of_lt (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn)),
              Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd⟩, Nat.mod_eq_zero_of_dvd hdvd⟩
  · intro d _
    rfl

lemma odd_of_mem_divisors_of_odd {n d : ℕ} (hn : Odd n) (hd : d ∈ n.divisors) : Odd d := by
  have hne : ¬ Even n := Nat.not_even_iff_odd.mpr hn
  rcases (Nat.mem_divisors.mp hd).1 with ⟨c, hc⟩
  by_cases hd2 : d % 2 = 0
  · have hev : Even d := Nat.even_iff.mpr hd2
    rcases hev with ⟨s, hs⟩
    have hevn : Even n := by
      use s * c
      rw [hc, hs]
      ring
    exact (hne hevn).elim
  · exact Nat.odd_iff.mpr (by omega)

lemma div_mem_divisors {n d : ℕ} (hd : d ∈ n.divisors) : n / d ∈ n.divisors := by
  rw [Nat.mem_divisors] at hd ⊢
  rcases hd with ⟨hdvd, hn0⟩
  exact ⟨Nat.div_dvd_of_dvd hdvd, hn0⟩

lemma cast_odd_zmod2_one {d : ℕ} (hd : Odd d) : (d : ZMod 2) = 1 := by
  exact hd.natCast_zmod_two

lemma pair_sum_zmod2 {n d : ℕ} (hn : Odd n) (hd : d ∈ n.divisors) :
    (d : ZMod 2) + ((n / d : ℕ) : ZMod 2) = 0 := by
  rw [cast_odd_zmod2_one (odd_of_mem_divisors_of_odd hn hd)]
  rw [cast_odd_zmod2_one (odd_of_mem_divisors_of_odd hn (div_mem_divisors hd))]
  decide

lemma div_div_cancel_of_mem {n d : ℕ} (hd : d ∈ n.divisors) : n / (n / d) = d := by
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
  have hd0 : d ≠ 0 := by
    intro h
    subst d
    simp at hdvd
    exact hn0 hdvd
  have hpos : 0 < d := Nat.pos_of_ne_zero hd0
  have hqpos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) hpos
  have hmul : n / d * d / (n / d) = d := Nat.mul_div_right d hqpos
  rwa [Nat.div_mul_cancel hdvd] at hmul

lemma my_eq_div_iff_mul_eq {n d : ℕ} (hd : d ∈ n.divisors) :
    d = n / d ↔ d * d = n := by
  have hdvd : d ∣ n := (Nat.mem_divisors.mp hd).1
  constructor
  · intro h
    have hmul : d * (n / d) = n := by
      rw [Nat.mul_comm]
      exact Nat.div_mul_cancel hdvd
    rw [← h] at hmul
    exact hmul
  · intro h
    have hpos : 0 < d := by
      by_contra h0
      have : d = 0 := by omega
      subst d
      simp at h
      exact (Nat.mem_divisors.mp hd).2 h.symm
    apply Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt hpos)
    simpa [Nat.mul_comm] using h

lemma sigma_zmod2_eq_zero_of_not_square {n : ℕ} (hn : Odd n) (hnsq : ¬ IsSquare n) :
    (sigmaFun n : ZMod 2) = 0 := by
  have hn0 : n ≠ 0 := by intro h; subst n; simp at hn
  rw [sigma_eq_sum_divisors hn0]
  have hne : ∀ d ∈ n.divisors, (d : ZMod 2) ≠ 0 → n / d ≠ d := by
    intro d hd hdz hfix
    have hmul : d * d = n := (my_eq_div_iff_mul_eq hd).mp hfix.symm
    exact hnsq ⟨d, hmul.symm⟩
  simpa using (Finset.sum_involution (s := n.divisors) (f := fun d => (d : ZMod 2))
    (g := fun d _ => n / d) (by intro d hd; exact pair_sum_zmod2 hn hd)
    hne (by intro d hd; exact div_mem_divisors hd)
    (by intro d hd; exact div_div_cancel_of_mem hd))

lemma sigma_zmod2_eq_one_of_square {n : ℕ} (hn : Odd n) (hsq : IsSquare n) :
    (sigmaFun n : ZMod 2) = 1 := by
  have hn0 : n ≠ 0 := by intro h; subst n; simp at hn
  rw [sigma_eq_sum_divisors hn0]
  rcases hsq with ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    intro h
    subst m
    simp at hm
    exact hn0 hm
  have hsqrt_eq : Nat.sqrt n = m := by rw [hm, Nat.sqrt_eq]
  have hsqrt_mem : Nat.sqrt n ∈ n.divisors := by
    rw [hsqrt_eq, hm]
    exact Nat.mem_divisors.mpr ⟨⟨m, rfl⟩, Nat.mul_ne_zero hm0 hm0⟩
  have hfix : ∀ d ∈ n.divisors, n / d = d ↔ d = Nat.sqrt n := by
    intro d hd
    constructor
    · intro h
      have hdd : d * d = n := (my_eq_div_iff_mul_eq hd).mp h.symm
      rw [← hdd, Nat.sqrt_eq]
    · intro h
      rw [h, hsqrt_eq, hm]
      exact Nat.mul_div_right m (Nat.pos_of_ne_zero hm0)
  have hsqrt_fixed : n / Nat.sqrt n = Nat.sqrt n := (hfix (Nat.sqrt n) hsqrt_mem).mpr rfl
  have hsum_erase :
      (∑ d ∈ n.divisors.erase (Nat.sqrt n), (d : ZMod 2)) = 0 := by
    simpa using (Finset.sum_involution (s := n.divisors.erase (Nat.sqrt n))
      (f := fun d => (d : ZMod 2)) (g := fun d _ => n / d)
      (by
        intro d hd
        exact pair_sum_zmod2 hn (Finset.mem_of_mem_erase hd))
      (by
        intro d hd hdz hfd
        have hdmem : d ∈ n.divisors := Finset.mem_of_mem_erase hd
        have hne_sqrt : d ≠ Nat.sqrt n := (Finset.mem_erase.mp hd).1
        exact hne_sqrt ((hfix d hdmem).mp hfd))
      (by
        intro d hd
        have hdmem : d ∈ n.divisors := Finset.mem_of_mem_erase hd
        have hne_sqrt : d ≠ Nat.sqrt n := (Finset.mem_erase.mp hd).1
        exact Finset.mem_erase.mpr ⟨fun h => hne_sqrt (by
          rw [(div_div_cancel_of_mem hdmem).symm, h]
          exact hsqrt_fixed), div_mem_divisors hdmem⟩)
      (by
        intro d hd
        exact div_div_cancel_of_mem (Finset.mem_of_mem_erase hd)))
  rw [← Finset.sum_erase_add _ _ hsqrt_mem]
  push_cast
  rw [hsum_erase, zero_add]
  exact cast_odd_zmod2_one (odd_of_mem_divisors_of_odd hn hsqrt_mem)

theorem OMA.solution : OMA.R_oeis_a229110_R1_H2_R1.H1 := by
  intro n k hn hk3 hsqiff hEq
  have hcastn : (n : ZMod 2) = 1 := hn.natCast_zmod_two
  have hcast : (sigmaFun n : ZMod 2) = (k : ZMod 2) := by
    have hc : ((sigmaFun n : ℕ) : ZMod 2) = ((k * n : ℕ) : ZMod 2) :=
      congrArg (fun x : ℕ => (x : ZMod 2)) hEq
    simpa [Nat.cast_mul, hcastn] using hc
  by_cases hs : IsSquare n
  · have hsig : (sigmaFun n : ZMod 2) = 1 := sigma_zmod2_eq_one_of_square hn hs
    have hkzero : (k : ZMod 2) = 0 := (hsqiff.mp hs).natCast_zmod_two
    rw [hsig, hkzero] at hcast
    norm_num at hcast
  · have hsig : (sigmaFun n : ZMod 2) = 0 := sigma_zmod2_eq_zero_of_not_square hn hs
    have hkodd : Odd k := Nat.not_even_iff_odd.mp (by
      intro hke
      exact hs (hsqiff.mpr hke))
    have hkone : (k : ZMod 2) = 1 := hkodd.natCast_zmod_two
    rw [hsig, hkone] at hcast
    norm_num at hcast
