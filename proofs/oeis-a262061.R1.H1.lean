import OMAReductions.R_oeis_a262061_R1
import Mathlib

namespace OeisA262061R1H1
private def maskB : ℕ := 141484
private def primB : ℕ := 510510

private def isPrime_small (n : ℕ) : Bool :=
  if n ≤ 17 then Nat.testBit maskB n else (Nat.gcd n primB == 1)

private lemma isPrime_small_le : (List.range 18).all (fun n => isPrime_small n == decide n.Prime) = true := by
  decide +kernel

private lemma primB_eq : primB = ∏ p ∈ (Finset.range 18).filter Nat.Prime, p := by
  decide +kernel

private lemma primB_dvd_of_prime (p : ℕ) (hp : p.Prime) (hle : p ≤ 17) : p ∣ primB := by
  rw [primB_eq]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩)

private lemma isPrime_small_iff (n : ℕ) (hn : n ≤ 360) : isPrime_small n = true ↔ n.Prime := by
  by_cases hle : n ≤ 17
  · have h := List.all_eq_true.mp isPrime_small_le n (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at h
    rw [h, decide_eq_true_eq]
  · simp only [isPrime_small, hle, ↓reduceIte, beq_iff_eq]
    constructor
    · intro hgcd
      by_contra hnp
      have hne1 : n ≠ 1 := by omega
      have hmp : n.minFac.Prime := Nat.minFac_prime hne1
      have hmd : n.minFac ∣ n := Nat.minFac_dvd n
      have hmsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
      have hmle : n.minFac ≤ 17 := by
        by_contra hgt
        have hnext : 19 ≤ n.minFac := by
          have hgap : (List.range 1).all (fun k => !decide (18 + k).Prime) = true := by decide +kernel
          by_contra hlt
          have hk := List.all_eq_true.mp hgap (n.minFac - 18) (List.mem_range.mpr (by omega))
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at hk
          rw [show 18 + (n.minFac - 18) = n.minFac by omega] at hk
          exact hk hmp
        nlinarith
      have hdp : n.minFac ∣ primB := primB_dvd_of_prime _ hmp hmle
      have hdg : n.minFac ∣ Nat.gcd n primB := Nat.dvd_gcd hmd hdp
      rw [hgcd] at hdg
      exact hmp.ne_one (Nat.eq_one_of_dvd_one hdg)
    · intro hp
      rw [primB_eq]
      exact Nat.Coprime.prod_right fun q hq => by
        have hq' := Finset.mem_filter.mp hq
        have hql : q < 18 := Finset.mem_range.mp hq'.1
        exact (Nat.coprime_primes hp hq'.2).mpr (by omega)

private def pWords : Array ℕ := #[104443357206361184517310291535551234275312073119143724542760908007568617562009829121271233089127981607959203989963110273799327235733116472382914908256888825347109055298389527716978660733868423618208874453872438501468918928157723923149278866187681794]
private def pVal (i : ℕ) : ℕ := (pWords[i / 64]! >>> (16 * (i % 64))) % 65536

private def noPrimeIn : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => (!isPrime_small lo) && noPrimeIn (lo + 1) len

private lemma noPrimeIn_spec : ∀ len lo, lo + len ≤ 361 → noPrimeIn lo len = true →
    ∀ x, lo ≤ x → x < lo + len → ¬ x.Prime
  | 0, _, _, _, _, h1, h2 => by omega
  | len + 1, lo, hle, h, x, h1, h2 => by
    simp only [noPrimeIn, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨hlo, hrest⟩
    by_cases hx : x = lo
    · subst hx
      intro hp
      have := (isPrime_small_iff x (by omega)).mpr hp
      rw [hlo] at this; exact Bool.noConfusion this
    · exact noPrimeIn_spec len (lo + 1) (by omega) hrest x (by omega) (by omega)

private def checkGap (i : ℕ) : Bool :=
  let a := pVal i
  let b := pVal (i + 1)
  (a < b) && (b ≤ 360) && isPrime_small b && noPrimeIn (a + 1) (b - a - 1)

private lemma checkGaps0 : (List.range 51).all (fun k => checkGap (0 + k)) = true := by decide +kernel

private lemma checkGap_all (i : ℕ) (hi : i < 51) : checkGap i = true := by
  have := List.all_eq_true.mp checkGaps0 (i - 0) (List.mem_range.mpr (by omega))
  rwa [show 0 + (i - 0) = i by omega] at this

private lemma count_eq_of_noPrime : ∀ len lo, (∀ x, lo ≤ x → x < lo + len → ¬ x.Prime) →
    Nat.count Nat.Prime (lo + len) = Nat.count Nat.Prime lo
  | 0, _, _ => by simp
  | len + 1, lo, hno => by
    rw [show lo + (len + 1) = (lo + len) + 1 by omega, Nat.count_succ,
      if_neg (hno (lo + len) (by omega) (by omega)), add_zero]
    exact count_eq_of_noPrime len lo (fun x hx1 hx2 => hno x hx1 (by omega))

private lemma pVal_eq_nth (i : ℕ) (hi : i < 52) : Nat.nth Nat.Prime i = pVal i := by
  induction i with
  | zero =>
    have hp0 : pVal 0 = 2 := by decide +kernel
    rw [hp0, Nat.nth_prime_zero_eq_two]
  | succ i ih =>
    have hg := checkGap_all i (by omega)
    simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at hg
    rcases hg with ⟨⟨⟨hab, hb_lt⟩, hbp⟩, hno⟩
    have hb_prime : (pVal (i + 1)).Prime := (isPrime_small_iff _ hb_lt).mp hbp
    have hno' := noPrimeIn_spec (pVal (i + 1) - pVal i - 1) (pVal i + 1) (by omega) hno
    have hcnt_eq := count_eq_of_noPrime (pVal (i + 1) - pVal i - 1) (pVal i + 1) hno'
    rw [show pVal i + 1 + (pVal (i + 1) - pVal i - 1) = pVal (i + 1) by omega] at hcnt_eq
    have ha_prime : (pVal i).Prime := by
      rw [← ih (by omega)]; exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hcnt_a : Nat.count Nat.Prime (pVal i) = i := by
      rw [← ih (by omega)]; exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
    have hcnt_b : Nat.count Nat.Prime (pVal (i + 1)) = i + 1 := by
      rw [hcnt_eq, Nat.count_succ, if_pos ha_prime, hcnt_a]
    have := Nat.nth_count hb_prime
    rwa [hcnt_b] at this


private lemma okAll : (List.range 50).all (fun j =>
    let n := j + 1
    let a := pVal (n - 1)
    let b := pVal n
    decide (2 ≤ a) && decide (2 ≤ b) && decide (b ^ n < a ^ (n + 1))) = true := by decide +kernel

end OeisA262061R1H1

theorem OMA.solution : OMA.R_oeis_a262061_R1.H1 := by
  intro n h1 h2
  have h := List.all_eq_true.mp OeisA262061R1H1.okAll (n - 1) (List.mem_range.mpr (by omega))
  simp only [show n - 1 + 1 = n by omega, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨ha2, hb2⟩, hpow⟩
  have hpa : OMA.S_oeis_a262061.prime n = OeisA262061R1H1.pVal (n - 1) := by
    unfold OMA.S_oeis_a262061.prime; exact OeisA262061R1H1.pVal_eq_nth (n - 1) (by omega)
  have hpb : OMA.S_oeis_a262061.prime (n + 1) = OeisA262061R1H1.pVal n := by
    unfold OMA.S_oeis_a262061.prime; simpa using OeisA262061R1H1.pVal_eq_nth n (by omega)
  rw [hpa, hpb]
  set a := OeisA262061R1H1.pVal (n - 1)
  set b := OeisA262061R1H1.pVal n
  have ha1 : (1 : ℝ) < (a : ℝ) := by
    have : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
    linarith
  have hb1 : (1 : ℝ) < (b : ℝ) := by
    have : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb2
    linarith
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos ha1
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hpowR : (b : ℝ) ^ n < (a : ℝ) ^ (n + 1) := by exact_mod_cast hpow
  have hlog_lt : (n : ℝ) * Real.log (b : ℝ) < ((n : ℝ) + 1) * Real.log (a : ℝ) := by
    have := Real.log_lt_log (by positivity) hpowR
    rwa [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one] at this
  have hratio : Real.log (b : ℝ) / Real.log (a : ℝ) < 1 + 1 / (n : ℝ) := by
    rw [div_lt_iff₀ hloga]
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hmul : (1 + 1 / (n : ℝ)) * Real.log (a : ℝ) = ((n : ℝ) + 1) * Real.log (a : ℝ) / (n : ℝ) := by field_simp
    rw [hmul, lt_div_iff₀ hn_pos]
    linarith
  have hexp_lt : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    have h1n : (1 : ℝ) + 1 / (n : ℝ) ≤ Real.exp (1 / (n : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (n : ℝ))]
    calc (1 + 1 / (n : ℝ)) ^ n ≤ (Real.exp (1 / (n : ℝ))) ^ n := pow_le_pow_left₀ (by positivity) h1n n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ _).symm
      _ = Real.exp 1 := by congr 1; field_simp
  have hpow_lt : (Real.log (b : ℝ) / Real.log (a : ℝ)) ^ n < (1 + 1 / (n : ℝ)) ^ n :=
    pow_lt_pow_left₀ hratio (by positivity) (by omega)
  linarith
