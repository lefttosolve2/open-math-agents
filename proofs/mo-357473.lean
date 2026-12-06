import OMAStatements.S_mo_357473
import Mathlib

/-!
# Least products of `r` distinct odd primes not of the form `n + φ(n)` (MathOverflow 357473)

Proves `OMA.S_mo_357473.main` (`7, 35, 195` for `r = 1, 2, 3`) via a single sound
prime-factorization evaluator `infoByPrimes [2, 3, 5, 7, 11, 13]` computing
`(Nat.totient m, decide (Squarefree m), m.primeFactors.card)` simultaneously for
`0 < m ≤ 195`, combined with kernel `rfl` witness search up to `195`.
-/

namespace OMA.P_mo_357473

private def smallPrimes13 : List ℕ := [2, 3, 5, 7, 11, 13]

private def isPrime195 (n : ℕ) : Bool :=
  decide (2 ≤ n) && smallPrimes13.all (fun p => p == n || n % p != 0)

private lemma small_prime_mem13 {p : ℕ} (hp : p.Prime) (hp13 : p ≤ 13) : p ∈ smallPrimes13 := by
  have h : ∀ q : Fin 14, Nat.Prime q.val → q.val ∈ smallPrimes13 := by decide
  exact h ⟨p, by omega⟩ hp

private lemma isPrime195_iff {n : ℕ} (hn : n ≤ 195) : isPrime195 n = true ↔ n.Prime := by
  constructor
  · intro h
    simp only [isPrime195, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq] at h
    rcases h with ⟨hn2, hall⟩
    by_contra hnp
    have hminP : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmin_le : n.minFac ≤ 13 := by
      by_contra! h14
      have hsq14 : 14 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left h14 2
      omega
    have hmin_lt : n.minFac < n := by
      have h2 := hminP.two_le
      have hsq : n.minFac * n.minFac ≤ n := by simpa [sq] using hmin_sq
      nlinarith
    have hallp := hall n.minFac (small_prime_mem13 hminP hmin_le)
    rcases hallp with heq | hmod
    · omega
    · exact hmod (Nat.dvd_iff_mod_eq_zero.mp hmin_dvd)
  · intro hp
    simp only [isPrime195, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
    refine ⟨hp.two_le, fun p hp_mem => ?_⟩
    have hpP : p.Prime := (by decide : ∀ q ∈ smallPrimes13, Nat.Prime q) p hp_mem
    by_cases hdvd : p ∣ n
    · left
      rcases hp.eq_one_or_self_of_dvd p hdvd with rfl | heq
      · exact False.elim (Nat.not_prime_one hpP)
      · exact heq
    · right
      exact fun hmod => hdvd (Nat.dvd_iff_mod_eq_zero.mpr hmod)

private def stripPow (p : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, m => (0, m)
  | fuel + 1, m =>
    if m % p == 0 then
      let res := stripPow p fuel (m / p)
      (res.1 + 1, res.2)
    else (0, m)

private lemma stripPow_spec (p : ℕ) (hp : 2 ≤ p) :
    ∀ fuel m : ℕ, 0 < m → m < 2 ^ fuel →
      let res := stripPow p fuel m
      p ^ res.1 * res.2 = m ∧ ¬ p ∣ res.2 ∧ 0 < res.2 ∧ res.2 ≤ m
  | 0, m, hm0, hm1 => by simp at hm1; omega
  | fuel + 1, m, hm0, hmlt => by
    by_cases hmod : m % p = 0
    · have hm_div_pos : 0 < m / p :=
        Nat.div_pos (Nat.le_of_dvd hm0 (Nat.dvd_of_mod_eq_zero hmod)) (by omega)
      have hm_div_le : m / p ≤ m / 2 := Nat.div_le_div_left hp (by omega)
      have hm_div_lt : m / p < 2 ^ fuel := by rw [pow_succ'] at hmlt; omega
      have ih := stripPow_spec p hp fuel (m / p) hm_div_pos hm_div_lt
      simp only [stripPow, beq_iff_eq.mpr hmod, ↓reduceIte]
      dsimp only at ih ⊢
      rcases ih with ⟨hmul, hndvd, hr0, hrle⟩
      refine ⟨?_, hndvd, hr0, le_trans hrle (Nat.div_le_self m p)⟩
      calc
        p ^ ((stripPow p fuel (m / p)).1 + 1) * (stripPow p fuel (m / p)).2
            = p * (p ^ (stripPow p fuel (m / p)).1 * (stripPow p fuel (m / p)).2) := by
              rw [pow_succ']; ring
        _ = p * (m / p) := by rw [hmul]
        _ = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    · simp only [stripPow, beq_iff_eq.not.mpr hmod, Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, fun hdvd => hmod (Nat.dvd_iff_mod_eq_zero.mp hdvd), hm0, le_rfl⟩

private def infoByPrimes : List ℕ → ℕ → ℕ × Bool × ℕ
  | [], r => if r ≤ 1 then (1, true, 0) else (r - 1, true, 1)
  | p :: ps, m =>
    let res := stripPow p 8 m
    let sub := infoByPrimes ps res.2
    if res.1 = 0 then sub
    else if res.1 = 1 then ((p - 1) * sub.1, sub.2.1, sub.2.2 + 1)
    else ((p - 1) * p ^ (res.1 - 1) * sub.1, false, sub.2.2 + 1)

private lemma infoByPrimes_spec :
    ∀ (ps : List ℕ) (m : ℕ),
      0 < m → m ≤ 195 → (∀ q ∈ ps, q.Prime) →
        (∀ q : ℕ, q.Prime → q ≤ 13 → q ∈ ps ∨ ¬ q ∣ m) →
        let info := infoByPrimes ps m
        info.1 = Nat.totient m ∧ (info.2.1 = true ↔ Squarefree m) ∧ info.2.2 = m.primeFactors.card
  | [], m, hm0, hm195, _, hcov => by
    simp only [infoByPrimes]
    by_cases hm1 : m ≤ 1
    · have : m = 1 := by omega
      subst this
      simp
    · simp only [hm1, ↓reduceIte]
      have hmP : m.Prime := by
        rw [← isPrime195_iff hm195]
        simp only [isPrime195, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq]
        refine ⟨by omega, fun p hp_mem => ?_⟩
        have hpP : p.Prime := (by decide : ∀ q ∈ smallPrimes13, Nat.Prime q) p hp_mem
        have hp13 : p ≤ 13 := (by decide : ∀ q ∈ smallPrimes13, q ≤ 13) p hp_mem
        rcases hcov p hpP hp13 with hmem | hndvd
        · exact False.elim (List.not_mem_nil hmem)
        · right; exact fun hmod => hndvd (Nat.dvd_iff_mod_eq_zero.mpr hmod)
      refine ⟨(Nat.totient_prime hmP).symm, ?_, ?_⟩
      · simp [hmP.squarefree]
      · simp [hmP.primeFactors]
  | p :: ps, m, hm0, hm195, hps, hcov => by
    have hpP : p.Prime := hps p List.mem_cons_self
    have hps' : ∀ q ∈ ps, q.Prime := fun q hq => hps q (List.mem_cons_of_mem p hq)
    have hsp := stripPow_spec p hpP.two_le 8 m hm0 (by omega)
    dsimp only at hsp
    rcases hsp with ⟨hmul, hndvd, hr0, hrle⟩
    let e := (stripPow p 8 m).1
    let r := (stripPow p 8 m).2
    have hcov_r : ∀ q : ℕ, q.Prime → q ≤ 13 → q ∈ ps ∨ ¬ q ∣ r := by
      intro q hqP hq13
      rcases hcov q hqP hq13 with hmem | hndvd_m
      · rcases List.mem_cons.mp hmem with rfl | hmem_ps
        · right; exact hndvd
        · left; exact hmem_ps
      · right; exact fun hqr => hndvd_m (dvd_trans hqr ⟨p ^ e, by rw [← hmul, mul_comm]⟩)
    have ih := infoByPrimes_spec ps r hr0 (le_trans hrle hm195) hps' hcov_r
    dsimp only at ih
    rcases ih with ⟨ih_phi, ih_sqf, ih_cnt⟩
    have hcop : Nat.Coprime (p ^ e) r := (hpP.coprime_iff_not_dvd.mpr hndvd).pow_left e
    have htot_mul : Nat.totient m = Nat.totient (p ^ e) * Nat.totient r := by
      rw [← hmul]; exact Nat.totient_mul hcop
    have hpf_union : m.primeFactors = (p ^ e).primeFactors ∪ r.primeFactors := by
      rw [← hmul]; exact Nat.primeFactors_mul (pow_ne_zero e hpP.ne_zero) hr0.ne'
    have hpf_disj : Disjoint (p ^ e).primeFactors r.primeFactors :=
      Nat.disjoint_primeFactors (pow_ne_zero e hpP.ne_zero) hr0.ne' |>.mpr hcop
    have hpf_card : m.primeFactors.card = (p ^ e).primeFactors.card + r.primeFactors.card := by
      rw [hpf_union, Finset.card_union_of_disjoint hpf_disj]
    have hsqf_mul : Squarefree m ↔ Squarefree (p ^ e) ∧ Squarefree r := by
      rw [← hmul]; exact Nat.squarefree_mul hcop
    simp only [infoByPrimes]
    by_cases he0 : (stripPow p 8 m).1 = 0
    · have hmeq : m = r := by rw [← hmul, he0, pow_zero, one_mul]
      simp only [he0, ↓reduceIte]
      change (infoByPrimes ps r).1 = Nat.totient m ∧
        ((infoByPrimes ps r).2.1 = true ↔ Squarefree m) ∧
        (infoByPrimes ps r).2.2 = m.primeFactors.card
      rw [hmeq]
      exact ⟨ih_phi, ih_sqf, ih_cnt⟩
    · simp only [he0, ↓reduceIte]
      have htot_pow : Nat.totient (p ^ e) = (p - 1) * p ^ (e - 1) := by
        rw [Nat.totient_prime_pow hpP (Nat.pos_of_ne_zero he0), mul_comm]
      have hpf_pe : (p ^ e).primeFactors = {p} := by
        rw [Nat.primeFactors_pow p he0, hpP.primeFactors]
      have hcard_pe : m.primeFactors.card = r.primeFactors.card + 1 := by
        rw [hpf_card, hpf_pe, Finset.card_singleton, add_comm]
      by_cases he1 : (stripPow p 8 m).1 = 1
      · simp only [he1, ↓reduceIte]
        change (p - 1) * (infoByPrimes ps r).1 = Nat.totient m ∧
          ((infoByPrimes ps r).2.1 = true ↔ Squarefree m) ∧
          (infoByPrimes ps r).2.2 + 1 = m.primeFactors.card
        have he1' : e = 1 := he1
        have hsqf_pe : Squarefree (p ^ 1) := by simpa using hpP.squarefree
        refine ⟨?_, ?_, ?_⟩
        · rw [htot_mul, htot_pow, he1', Nat.sub_self, pow_zero, mul_one, ih_phi]
        · rw [hsqf_mul, he1', and_iff_right hsqf_pe]; exact ih_sqf
        · rw [hcard_pe, ih_cnt]
      · simp only [he1, ↓reduceIte]
        change (p - 1) * p ^ (e - 1) * (infoByPrimes ps r).1 = Nat.totient m ∧
          (false = true ↔ Squarefree m) ∧
          (infoByPrimes ps r).2.2 + 1 = m.primeFactors.card
        have he2 : 2 ≤ e := by omega
        have hnot_sqf : ¬ Squarefree (p ^ e) := by
          intro hsq
          have hp2_dvd : p * p ∣ p ^ e := by
            rw [← sq]; exact pow_dvd_pow p he2
          exact hpP.ne_one (Nat.isUnit_iff.mp (hsq p hp2_dvd))
        refine ⟨?_, ?_, ?_⟩
        · rw [htot_mul, htot_pow, ih_phi]
        · simp [hsqf_mul, hnot_sqf]
        · rw [hcard_pe, ih_cnt]

private def fastPhi (n : ℕ) : ℕ :=
  if n = 0 then 0 else (infoByPrimes smallPrimes13 n).1

private lemma fastPhi_eq {n : ℕ} (hn : n ≤ 195) : fastPhi n = Nat.totient n := by
  by_cases hn0 : n = 0
  · subst hn0; simp [fastPhi]
  · simp only [fastPhi, hn0, ↓reduceIte]
    exact (infoByPrimes_spec smallPrimes13 n (Nat.pos_of_ne_zero hn0) hn
      (by decide : ∀ q ∈ smallPrimes13, Nat.Prime q)
      (fun q hqP hq13 => Or.inl (small_prime_mem13 hqP hq13))).1

private def isOddSqfreeProdBool (r N : ℕ) : Bool :=
  (N % 2 == 1) && (infoByPrimes smallPrimes13 N).2.1 && ((infoByPrimes smallPrimes13 N).2.2 == r)

private lemma isOddSqfreeProdBool_iff {r N : ℕ} (hN0 : 0 < N) (hN : N ≤ 195) :
    isOddSqfreeProdBool r N = true ↔ OMA.S_mo_357473.OddSqfreeProd r N := by
  have hspec := infoByPrimes_spec smallPrimes13 N hN0 hN
    (by decide : ∀ q ∈ smallPrimes13, Nat.Prime q)
    (fun q hqP hq13 => Or.inl (small_prime_mem13 hqP hq13))
  dsimp only at hspec
  unfold isOddSqfreeProdBool OMA.S_mo_357473.OddSqfreeProd
  simp only [Bool.and_eq_true, beq_iff_eq, Nat.odd_iff]
  rw [hspec.2.1, hspec.2.2, and_assoc]

private def hasSolBool (N : ℕ) : Bool :=
  (List.range N).any fun n => (n + fastPhi n) == N

private lemma hasSolBool_iff {N : ℕ} (hN0 : 0 < N) (hN : N ≤ 195) :
    hasSolBool N = true ↔ ∃ n : ℕ, n + Nat.totient n = N := by
  unfold hasSolBool
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨n, hnN, heq⟩
    exact ⟨n, by rw [← fastPhi_eq (by omega)]; exact heq⟩
  · rintro ⟨n, heq⟩
    have hnN : n ≤ N := by omega
    by_cases hnlt : n < N
    · exact ⟨n, hnlt, by rw [fastPhi_eq (by omega)]; exact heq⟩
    · have hne : n = N := by omega
      subst hne
      have htot0 : Nat.totient n = 0 := by omega
      have hpos : 0 < Nat.totient n := Nat.totient_pos.mpr hN0
      omega

private def checkRange : ℕ → ℕ → (ℕ → Bool) → Bool
  | _, 0, _ => true
  | start, len + 1, f => f start && checkRange (start + 1) len f

private lemma checkRange_eq_true (f : ℕ → Bool) :
    ∀ len start, checkRange start len f = true ↔ ∀ k, start ≤ k → k < start + len → f k = true
  | 0, start => by simp [checkRange]; omega
  | len + 1, start => by
    rw [checkRange, Bool.and_eq_true, checkRange_eq_true f len (start + 1)]
    constructor
    · rintro ⟨h0, hrest⟩ k h1 h2
      rcases eq_or_lt_of_le h1 with rfl | hgt
      · exact h0
      · exact hrest k hgt (by omega)
    · intro h
      refine ⟨h start le_rfl (by omega), fun k h1 h2 => h k (by omega) (by omega)⟩

private def checkLeast (r target : ℕ) : Bool :=
  isOddSqfreeProdBool r target && !(hasSolBool target) &&
    checkRange 1 (target - 1) (fun N => !(isOddSqfreeProdBool r N) || hasSolBool N)

private lemma checkLeast_sound {r target : ℕ} (ht0 : 0 < target) (ht195 : target ≤ 195)
    (hchk : checkLeast r target = true) :
    IsLeast {N | OMA.S_mo_357473.OddSqfreeProd r N ∧ ∀ n : ℕ, n + Nat.totient n ≠ N} target := by
  unfold checkLeast at hchk
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchk
  rcases hchk with ⟨⟨htarg_prod, htarg_nosol⟩, hbelow⟩
  rw [checkRange_eq_true] at hbelow
  refine ⟨⟨(isOddSqfreeProdBool_iff ht0 ht195).mp htarg_prod, fun n heq => ?_⟩, ?_⟩
  · have hsol : hasSolBool target = true := (hasSolBool_iff ht0 ht195).mpr ⟨n, heq⟩
    rw [htarg_nosol] at hsol
    cases hsol
  · rintro N ⟨hNprod, hNnosol⟩
    by_contra hlt
    have hN0 : 0 < N := hNprod.1.pos
    have hNlt : N < target := by omega
    have hN_chk := hbelow N hN0 (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at hN_chk
    have hNtrue : isOddSqfreeProdBool r N = true :=
      (isOddSqfreeProdBool_iff hN0 (by omega)).mpr hNprod
    rcases hN_chk with hfalse | hsol
    · rw [hNtrue] at hfalse; cases hfalse
    · rcases (hasSolBool_iff hN0 (by omega)).mp hsol with ⟨n, heq⟩
      exact hNnosol n heq

end OMA.P_mo_357473

theorem OMA.solution : type_of% @OMA.S_mo_357473.main := by
  have h1 : OMA.P_mo_357473.checkLeast 1 7 = true := by decide +kernel
  have h2 : OMA.P_mo_357473.checkLeast 2 35 = true := by decide +kernel
  have h3 : OMA.P_mo_357473.checkLeast 3 195 = true := by decide +kernel
  exact ⟨OMA.P_mo_357473.checkLeast_sound (by norm_num) (by norm_num) h1,
    OMA.P_mo_357473.checkLeast_sound (by norm_num) (by norm_num) h2,
    OMA.P_mo_357473.checkLeast_sound (by norm_num) (by norm_num) h3⟩
