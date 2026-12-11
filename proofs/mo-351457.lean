import OMAStatements.S_mo_351457

private def primes43 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isPrimeBool (n : ℕ) : Bool :=
  2 ≤ n && primes43.all fun d => decide (n < d * d) || decide (n % d != 0)

private theorem primes43_cover :
    ∀ d ∈ Finset.Icc 2 46, d.Prime → d ∈ primes43 := by decide

private theorem primes43_prime : ∀ d ∈ primes43, Nat.Prime d := by decide

private lemma isPrimeBool_iff (n : ℕ) (hn : n ≤ 2161) : isPrimeBool n = true ↔ n.Prime := by
  unfold isPrimeBool
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
    ne_eq]
  constructor
  · rintro ⟨h2, hall⟩
    by_contra hnot
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hpd : p ∣ n := Nat.minFac_dvd n
    have hpsq : p * p ≤ n := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega) hnot
    have hp_ge2 : 2 ≤ p := hp.two_le
    have hp_le46 : p ≤ 46 := by nlinarith
    have hpmem : p ∈ primes43 := primes43_cover p (Finset.mem_Icc.mpr ⟨hp_ge2, hp_le46⟩) hp
    rcases hall p hpmem with hgt | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hpd)
  · intro hp
    refine ⟨hp.two_le, fun d hd => ?_⟩
    by_cases hlt : n < d * d
    · exact Or.inl hlt
    · right
      have hd_prime : d.Prime := primes43_prime d hd
      have hdn : d < n := by
        have h2d : 2 ≤ d := hd_prime.two_le
        nlinarith
      intro hmod
      have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero hmod
      rcases hp.eq_one_or_self_of_dvd d hdvd with h1 | hself
      · exact hd_prime.ne_one h1
      · omega

private def sumIco : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, n, lo, hi => if hi ≤ lo then 0 else n % lo
  | fuel + 1, n, lo, hi =>
    if hi ≤ lo then 0
    else if lo + 1 = hi then n % lo
    else sumIco fuel n lo ((lo + hi) / 2) + sumIco fuel n ((lo + hi) / 2) hi

private lemma sumIco_eq (fuel n lo hi : ℕ) (hfuel : hi - lo ≤ 2 ^ fuel) :
    sumIco fuel n lo hi = ∑ k ∈ Finset.Ico lo hi, n % k := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold sumIco
    have hdiff : hi - lo ≤ 1 := by simpa using hfuel
    split_ifs with hle
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
    · have h1 : lo + 1 = hi := by omega
      subst h1
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
  | succ fuel ih =>
    unfold sumIco
    split_ifs with hle h1
    · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]
    · subst h1
      rw [Nat.Ico_succ_singleton, Finset.sum_singleton]
    · have hlt : lo + 1 < hi := by omega
      have hlm : lo < (lo + hi) / 2 := by omega
      have hmh : (lo + hi) / 2 < hi := by omega
      have h2f : hi - lo ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hfuel
      have hf1 : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by omega
      have hf2 : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by omega
      rw [ih lo ((lo + hi) / 2) hf1, ih ((lo + hi) / 2) hi hf2,
        Finset.sum_Ico_consecutive _ hlm.le hmh.le]

private def SMod (n : ℕ) : ℕ :=
  (sumIco 12 n 1 (n + 1)) % n

private lemma SMod_eq {n : ℕ} (hn : n ≤ 2161) : SMod n = OMA.S_mo_351457.S n % n := by
  unfold SMod OMA.S_mo_351457.S
  rw [sumIco_eq 12 n 1 (n + 1) (by omega),
    show Finset.Ico 1 (n + 1) = Finset.Icc 1 n from by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega]

private def checkP (p : ℕ) : Bool :=
  let lhs := isPrimeBool p && (SMod p == 0)
  let rhs := p == 2 || p == 11 || p == 17 || p == 2161
  lhs == rhs

private def checkRange : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if hi < lo then true else checkP lo
  | fuel + 1, lo, hi =>
    if hi < lo then true
    else if lo = hi then checkP lo
    else checkRange fuel lo ((lo + hi) / 2) && checkRange fuel ((lo + hi) / 2 + 1) hi

private lemma checkRange_sound {fuel lo hi : ℕ} (hfuel : hi + 1 - lo ≤ 2 ^ fuel)
    (h : checkRange fuel lo hi = true) :
    ∀ p, lo ≤ p → p ≤ hi → checkP p = true := by
  induction fuel generalizing lo hi with
  | zero =>
    intro p hlo hhi
    unfold checkRange at h
    have hdiff : hi + 1 - lo ≤ 1 := by simpa using hfuel
    split_ifs at h with hlt
    · omega
    · have : p = lo := by omega
      subst this; exact h
  | succ fuel ih =>
    intro p hlo hhi
    unfold checkRange at h
    split_ifs at h with hlt heq
    · omega
    · subst heq; rw [show p = lo by omega]; exact h
    · simp only [Bool.and_eq_true] at h
      have h2f : hi + 1 - lo ≤ 2 * 2 ^ fuel := by simpa [pow_succ'] using hfuel
      have hf1 : (lo + hi) / 2 + 1 - lo ≤ 2 ^ fuel := by omega
      have hf2 : hi + 1 - ((lo + hi) / 2 + 1) ≤ 2 ^ fuel := by omega
      by_cases hpm : p ≤ (lo + hi) / 2
      · exact ih hf1 h.1 p hlo hpm
      · exact ih hf2 h.2 p (by omega) hhi

private theorem blk0 : checkRange 8 0 250 = true := by decide
private theorem blk1 : checkRange 8 251 500 = true := by decide
private theorem blk2 : checkRange 8 501 750 = true := by decide
private theorem blk3 : checkRange 8 751 1000 = true := by decide
private theorem blk4 : checkRange 8 1001 1250 = true := by decide
private theorem blk5 : checkRange 8 1251 1500 = true := by decide
private theorem blk6a : checkRange 7 1501 1625 = true := by decide
private theorem blk6b : checkRange 7 1626 1750 = true := by decide
private theorem blk7a : checkRange 7 1751 1875 = true := by decide
private theorem blk7b : checkRange 7 1876 2000 = true := by decide
private theorem blk8a : checkRange 7 2001 2080 = true := by decide
private theorem blk8b : checkRange 7 2081 2161 = true := by decide

theorem OMA.solution : type_of% @OMA.S_mo_351457.main := by
  intro p hp2161
  have hchk : checkP p = true :=
    if h0 : p ≤ 250 then checkRange_sound (by decide) blk0 p (by omega) h0
    else if h1 : p ≤ 500 then checkRange_sound (by decide) blk1 p (by omega) h1
    else if h2 : p ≤ 750 then checkRange_sound (by decide) blk2 p (by omega) h2
    else if h3 : p ≤ 1000 then checkRange_sound (by decide) blk3 p (by omega) h3
    else if h4 : p ≤ 1250 then checkRange_sound (by decide) blk4 p (by omega) h4
    else if h5 : p ≤ 1500 then checkRange_sound (by decide) blk5 p (by omega) h5
    else if h6a : p ≤ 1625 then checkRange_sound (by decide) blk6a p (by omega) h6a
    else if h6b : p ≤ 1750 then checkRange_sound (by decide) blk6b p (by omega) h6b
    else if h7a : p ≤ 1875 then checkRange_sound (by decide) blk7a p (by omega) h7a
    else if h7b : p ≤ 2000 then checkRange_sound (by decide) blk7b p (by omega) h7b
    else if h8a : p ≤ 2080 then checkRange_sound (by decide) blk8a p (by omega) h8a
    else checkRange_sound (by decide) blk8b p (by omega) hp2161
  unfold checkP at hchk
  simp only [beq_iff_eq] at hchk
  have hlhs : (isPrimeBool p && (SMod p == 0)) = true ↔ p.Prime ∧ 1 < Nat.gcd p (OMA.S_mo_351457.S p) := by
    simp only [Bool.and_eq_true, beq_iff_eq, isPrimeBool_iff p hp2161, SMod_eq hp2161]
    constructor
    · rintro ⟨hp, hmod⟩
      refine ⟨hp, ?_⟩
      have hdvd : p ∣ OMA.S_mo_351457.S p := Nat.dvd_of_mod_eq_zero hmod
      rw [Nat.gcd_eq_left hdvd]
      exact hp.one_lt
    · rintro ⟨hp, hgcd⟩
      refine ⟨hp, ?_⟩
      have hdvd_p : Nat.gcd p (OMA.S_mo_351457.S p) ∣ p := Nat.gcd_dvd_left _ _
      rcases hp.eq_one_or_self_of_dvd _ hdvd_p with h1 | heq
      · omega
      · have hdvd_S : p ∣ OMA.S_mo_351457.S p := by
          have h := Nat.gcd_dvd_right p (OMA.S_mo_351457.S p)
          rwa [heq] at h
        exact Nat.mod_eq_zero_of_dvd hdvd_S
  have hrhs : (p == 2 || p == 11 || p == 17 || p == 2161) = true ↔
      p ∈ ({2, 11, 17, 2161} : Finset ℕ) := by
    simp [Finset.mem_insert, Finset.mem_singleton, or_assoc]
  rw [← hlhs, ← hrhs, hchk]
