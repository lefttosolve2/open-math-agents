import OMAStatements.S_oeis_a376256

/-!
For f(n) = φ(σ(n)), we rule out even a two-step predecessor of 254731536.
First enumerate the possible σ(n) by inverting φ. Inverting σ on those
values leaves two even candidates, each excluded by its prime divisors
from the image of φ. The finite certificates below run in the kernel.

In the 2024 discussion of OEIS A376256, Andrew Howroyd suggested inverting
φ, and Kevin Ryde counted five immediate predecessors and suggested
continuing backwards. See https://oeis.org/history?seq=A376256&start=30 .
-/

namespace OMA.S_oeis_a376256

private def selectedDivisors : List ℕ → List ℕ
  | [] => [1]
  | p :: ps =>
    let ds := selectedDivisors ps
    ds ++ ds.map (p * ·)

private lemma dvd_selectedDivisors {ps : List ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    {d : ℕ} (h : d ∣ ps.prod) : d ∈ selectedDivisors ps := by
  induction ps generalizing d with
  | nil =>
    simpa [selectedDivisors] using h
  | cons p ps ih =>
    obtain ⟨u, v, hu, hv, rfl⟩ := dvd_mul.mp (show d ∣ p * ps.prod from h)
    have hvm := ih (fun q hq ↦ hp q (by simp [hq])) hv
    rcases (Nat.dvd_prime (hp p (by simp))).mp hu with rfl | rfl
    · simp [selectedDivisors, hvm]
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨v, hvm, rfl⟩)

private def inversePhi : List ℕ → ℕ → List ℕ
  | [], t => if t = 1 then [1] else []
  | p :: ps, t =>
    inversePhi ps t ++ (List.range (Nat.log p t + 1)).flatMap (fun e =>
      let d := p ^ e * (p - 1)
      if d ∣ t then (inversePhi ps (t / d)).map (p ^ (e + 1) * ·) else [])

private theorem mem_inversePhi {ps : List ℕ} (hps : ∀ p ∈ ps, Nat.Prime p)
    {n t : ℕ} (hn : n ≠ 0) (ht : n.totient = t)
    (hdiv : ∀ p, p.Prime → p ∣ n → p ∈ ps) : n ∈ inversePhi ps t := by
  induction ps generalizing n t with
  | nil =>
    have hn1 : n = 1 := by
      by_contra h1
      obtain ⟨p,hp,hpn⟩ := Nat.exists_prime_and_dvd h1
      simpa using hdiv p hp hpn
    subst n
    simp [inversePhi, ← ht]
  | cons p ps ih =>
    have hp : p.Prime := hps p (by simp)
    have hps' : ∀ q ∈ ps, Nat.Prime q := fun q hq ↦ hps q (by simp [hq])
    by_cases hpn : p ∣ n
    · let m := ordCompl[p] n
      have hnm : p ^ (n.factorization p) * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
      have hm : m ≠ 0 := by intro h; simp [h] at hnm; omega
      have he : n.factorization p ≠ 0 := (hp.factorization_pos_of_dvd hn hpn).ne'
      obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero he
      rw [he] at hnm
      have ht' : p ^ e * (p - 1) * m.totient = t := by
        rw [← Nat.totient_prime_pow_succ hp, ← Nat.totient_mul ((Nat.coprime_ordCompl hp hn).pow_left (e + 1)), hnm, ht]
      have dm : p ^ e * (p - 1) ∣ t := ⟨_, ht'.symm⟩
      have htpos : t ≠ 0 := by rw [← ht]; exact (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)).ne'
      have hbound := Nat.le_of_dvd (Nat.pos_of_ne_zero htpos)
        (dvd_trans (dvd_mul_right (p ^ e) (p - 1)) dm)
      have hlog : e ≤ Nat.log p t := (Nat.le_log_iff_pow_le hp.one_lt htpos).mpr hbound
      have hdm : m.totient = t / (p ^ e * (p - 1)) := by
        have hdpos : 0 < p ^ e * (p - 1) := by exact Nat.mul_pos (pow_pos hp.pos _) (by have := hp.two_le; omega)
        rw [← ht', Nat.mul_div_cancel_left _ hdpos]
      have hmm := ih hps' hm hdm (fun q hq hqm => by
        have hqmem := hdiv q hq (hqm.trans (Nat.ordCompl_dvd n p))
        have hqp : q ≠ p := by
          rintro rfl
          exact Nat.not_dvd_ordCompl hp hn hqm
        exact List.mem_of_ne_of_mem hqp hqmem)
      rw [inversePhi]
      apply List.mem_append_right
      apply List.mem_flatMap.mpr
      refine ⟨e, List.mem_range.mpr (by omega), ?_⟩
      simp only [if_pos dm]
      exact List.mem_map.mpr ⟨m, hmm, hnm⟩
    · rw [inversePhi]
      apply List.mem_append_left
      apply ih hps' hn ht
      intro q hq hqn
      exact List.mem_of_ne_of_mem (fun h : q = p ↦ hpn (h ▸ hqn)) (hdiv q hq hqn)

private def phiPrimeList : List ℕ := [31841443, 21227629, 7075877, 3746053, 832457, 220357, 73453, 41617, 20809, 13873, 3469, 613, 409, 307, 137, 103, 73, 37, 19, 17, 13, 7, 5, 3, 2]
private def phiFactorList : List ℕ := [2, 2, 2, 2, 3, 3, 17, 17, 6121]
private def phiTargets : List ℕ := [254808457,255564299,261807449,275959177,403324989,445780209,445780251,477621645,509463088,509616914,511128598,523614898,537766652,551918354,594373612,636828860,764194632,764194644,764194716,806649978,891560418,891560502,955243290]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem totient_targets {n : ℕ} (h : n.totient = 254731536) : n ∈ phiTargets := by
  have hfp : ∀ p ∈ phiFactorList, Nat.Prime p := by
    norm_num [phiFactorList, List.forall_mem_cons]
  have hpp : ∀ p ∈ phiPrimeList, Nat.Prime p := by
    norm_num [phiPrimeList, List.forall_mem_cons]
  have hcov : ∀ d ∈ (selectedDivisors phiFactorList).eraseDups,
      d+1 ∈ phiPrimeList ∨ ∃ q ∈ ([2,3,5,7,11,13,19,31,101,139,239,421,661,7159] : List ℕ),
        q ∣ d+1 ∧ 1 < q ∧ q < d+1 := by decide
  have hcert : ∀ x ∈ inversePhi phiPrimeList 254731536, x ∈ phiTargets := by decide
  apply hcert
  apply mem_inversePhi hpp (by rintro rfl; simp at h) h
  intro p hp hpn
  have hdvd := Nat.totient_dvd_of_dvd hpn
  rw [Nat.totient_prime hp, h] at hdvd
  have hd := dvd_selectedDivisors hfp (d := p - 1) (by exact hdvd)
  have eqp : p - 1 + 1 = p := by have := hp.two_le; omega
  obtain hh | ⟨q, _, hq, hqt, hqp⟩ := hcov _ (by simpa using hd)
  · simpa [eqp] using hh
  · rw [eqp] at hq hqp
    rcases (Nat.dvd_prime hp).mp hq with hq | hq <;> omega

open ArithmeticFunction
private theorem sigma_large_decomp {n L : ℕ} (hn : n ≠ 0) (hL : L.Prime)
    (hd : L ∣ ArithmeticFunction.sigma 1 n) :
    ∃ p e r : ℕ, p.Prime ∧ 0 < e ∧ n = p^e*r ∧
      L ∣ (∑ i ∈ Finset.range (e+1), p^i) ∧
      ArithmeticFunction.sigma 1 n =
        (∑ i ∈ Finset.range (e+1), p^i) * ArithmeticFunction.sigma 1 r := by
  rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn] at hd
  simp only [mul_one] at hd
  obtain ⟨p, hpn, hsum⟩ := (hL.prime.dvd_finsetProd_iff _).mp hd
  have hp := Nat.prime_of_mem_primeFactors hpn
  refine ⟨p, n.factorization p, n / p ^ n.factorization p, hp,
    hp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpn),
    (Nat.ordProj_mul_ordCompl_eq_self n p).symm, hsum, ?_⟩
  calc
    sigma 1 n = sigma 1 ((p ^ n.factorization p) * (n / p ^ n.factorization p)) :=
      congrArg (sigma 1) (Nat.ordProj_mul_ordCompl_eq_self n p).symm
    _ = _ := by rw [isMultiplicative_sigma.map_mul_of_coprime
                      ((Nat.coprime_ordCompl hp hn).pow_left _), sigma_one_apply_prime_pow hp]

private def geomVal (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e+1 => geomVal p e + p^(e+1)

private theorem geomVal_eq (p e : ℕ) : geomVal p e = ∑ i ∈ Finset.range (e+1), p^i := by
  induction e with
  | zero => simp [geomVal]
  | succ e ih => rw [geomVal, Finset.sum_range_succ, ih]

private theorem pow_le_geomVal (p e : ℕ) : p^e ≤ geomVal p e := by
  cases e <;> simp [geomVal]

private theorem geomVal_strict {e : ℕ} (he : 0 < e) : StrictMono (fun p => geomVal p e) := by
  intro p q hpq
  cases e with
  | zero => omega
  | succ e =>
    simp only [geomVal]
    apply Nat.add_lt_add_of_le_of_lt
    · simp only [geomVal_eq]
      exact Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left hpq.le i
    · exact Nat.pow_lt_pow_left hpq (by omega)

-- Find a bracket for a possible base; the checker verifies the bracket independently.
private def geomBracket (d e : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _ => lo
  | steps+1, lo, hi =>
    if hi ≤ lo + 1 then lo else
      let m := (lo + hi) / 2
      if m^(e+1)-1 ≤ d*(m-1) then geomBracket d e steps m hi
      else geomBracket d e steps lo m

private def geomCandidate (d e : ℕ) : ℕ :=
  if e = 1 then d-1 else geomBracket d e 30 1 (2^(30/e+1)+1)

-- Every prime passes a short trial-divisor sieve.
private def sieveOK (q : ℕ) : Bool :=
  (List.range 258).all fun b => decide (b ≤ 1 ∨ q ≤ b ∨ ¬ b ∣ q)

private theorem sieveOK_prime {q : ℕ} (hq : q.Prime) : sieveOK q = true := by
  apply List.all_eq_true.mpr
  intro b _
  apply decide_eq_true
  by_cases hb : b ∣ q
  · rcases (Nat.dvd_prime hq).mp hb with rfl | rfl <;> omega
  · exact Or.inr (Or.inr hb)

private def sigmaCertificate (L u : ℕ) : Bool :=
  (List.range (u+1)).all fun d =>
    if d = 0 ∨ ¬ d ∣ u then true else
      (List.range 30).all fun e =>
        if e = 0 then true else
          let s := L*d
          let q := geomCandidate s e
          decide (geomVal q e ≤ s ∧ s < geomVal (q+1) e) &&
            (if geomVal q e = s ∧ sieveOK q = true then
              (List.range (u / d + 1)).all fun r =>
                decide (ArithmeticFunction.sigma 1 r ≠ u / d ∨ ¬ Even (q^e*r) ∨
                  q^e*r = 509463092 ∨ q^e*r = 509463142)
             else true)

private theorem sigmaCertificate_sound {L u n : ℕ} (hl : L.Prime) (hU : u ≠ 0)
    (hb : L*u < 2^30) (hc : sigmaCertificate L u = true)
    (h : ArithmeticFunction.sigma 1 n = L*u) (heven : Even n) :
    n = 509463092 ∨ n = 509463142 := by
  have hσ : 0 < ArithmeticFunction.sigma 1 n := by rw [h]; exact Nat.mul_pos hl.pos (by omega)
  have hn : n ≠ 0 := by rintro rfl; simp at hσ
  obtain ⟨p,e,r,hp,he,hnr,hd,hm⟩ := sigma_large_decomp hn hl (h ▸ dvd_mul_right L u)
  rw [← geomVal_eq] at hd hm
  obtain ⟨d,hd⟩ := hd
  have hdu : u = d * ArithmeticFunction.sigma 1 r := by
    rw [h, hd, Nat.mul_assoc] at hm
    exact Nat.eq_of_mul_eq_mul_left hl.pos hm
  have hd0 : d ≠ 0 := by rintro rfl; exact hU (by simpa using hdu)
  have hdv : d ∣ u := ⟨_,hdu⟩
  have hdl : d < u+1 := Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) hdv)
  have hv : ArithmeticFunction.sigma 1 r = u / d := by rw [hdu, Nat.mul_div_cancel_left _ (by omega)]
  have hr0 : r ≠ 0 := by rintro rfl; exact hn (by simpa using hnr)
  have hr : r ≤ u / d := by
    rw [← hv, ArithmeticFunction.sigma_one_apply]
    exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_rfl, hr0⟩)
  have heb : e < 30 := by
    by_contra! hh
    have a : 2^30 ≤ 2^e := Nat.pow_le_pow_right (by decide) hh
    have b := Nat.pow_le_pow_left hp.two_le e
    have c := pow_le_geomVal p e
    have g : geomVal p e ∣ L*u := ⟨_,h.symm.trans hm⟩
    have z := Nat.le_of_dvd (Nat.mul_pos hl.pos (Nat.pos_of_ne_zero hU)) g
    omega
  have hh := List.all_eq_true.mp hc d (List.mem_range.mpr hdl)
  simp only [hd0,hdv,not_true_eq_false,or_self,if_false] at hh
  have hh := List.all_eq_true.mp hh e (List.mem_range.mpr heb)
  simp only [Nat.ne_of_gt he,if_false,Bool.and_eq_true,decide_eq_true_eq] at hh
  let q := geomCandidate (L*d) e
  have hq : p = q := by
    have ha : geomVal q e ≤ geomVal p e := hd ▸ hh.1.1
    have hb' : geomVal p e < geomVal (q+1) e := hd ▸ hh.1.2
    have ha' := (geomVal_strict he).le_iff_le.mp ha
    have hb'' := (geomVal_strict he).lt_iff_lt.mp hb'
    omega
  have v := hh.2
  change (if geomVal q e = L*d ∧ sieveOK q = true then _ else _) = true at v
  rw [if_pos ⟨hq ▸ hd, hq ▸ sieveOK_prime hp⟩] at v
  have v' := List.all_eq_true.mp v r (List.mem_range.mpr (by omega))
  simp only [decide_eq_true_eq] at v'
  change p = geomCandidate (L*d) e at hq
  rw [← hq, ← hnr] at v'
  exact (v'.resolve_left (not_not_intro hv)).resolve_left (not_not_intro heven)

set_option maxHeartbeats 1000000 in
private theorem sigPrime73453 : Nat.Prime 73453 := by norm_num1

set_option maxHeartbeats 1000000 in
private theorem sigPrime832457 : Nat.Prime 832457 := by norm_num1

set_option maxHeartbeats 1000000 in
private theorem sigPrime7075877 : Nat.Prime 7075877 := by norm_num1

set_option maxHeartbeats 1000000 in
private theorem sigPrime21227629 : Nat.Prime 21227629 := by norm_num1

set_option maxHeartbeats 1000000 in
private theorem sigPrime31841443 : Nat.Prime 31841443 := by norm_num1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert1 : sigmaCertificate 73453 3469 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert2 : sigmaCertificate 832457 307 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert3 : sigmaCertificate 7075877 37 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert4 : sigmaCertificate 21227629 13 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert5 : sigmaCertificate 7075877 57 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert6 : sigmaCertificate 21227629 21 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert7 : sigmaCertificate 7075877 63 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert8 : sigmaCertificate 31841443 15 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert9 : sigmaCertificate 31841443 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert10 : sigmaCertificate 73453 6938 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert11 : sigmaCertificate 832457 614 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert12 : sigmaCertificate 7075877 74 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert13 : sigmaCertificate 7075877 76 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert14 : sigmaCertificate 21227629 26 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert15 : sigmaCertificate 21227629 28 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert16 : sigmaCertificate 31841443 20 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert17 : sigmaCertificate 31841443 24 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert18 : sigmaCertificate 21227629 36 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert19 : sigmaCertificate 7075877 108 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert20 : sigmaCertificate 7075877 114 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert21 : sigmaCertificate 21227629 42 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert22 : sigmaCertificate 7075877 126 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
private theorem sigCert23 : sigmaCertificate 31841443 30 = true := by decide +kernel

private theorem sigma_predecessor {n : ℕ} (ht : ArithmeticFunction.sigma 1 n ∈ phiTargets) (he : Even n) :
    n = 509463092 ∨ n = 509463142 := by
  simp only [phiTargets, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact sigmaCertificate_sound (L := 73453) (u := 3469) sigPrime73453 (by decide) (by decide) sigCert1 h he
  · exact sigmaCertificate_sound (L := 832457) (u := 307) sigPrime832457 (by decide) (by decide) sigCert2 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 37) sigPrime7075877 (by decide) (by decide) sigCert3 h he
  · exact sigmaCertificate_sound (L := 21227629) (u := 13) sigPrime21227629 (by decide) (by decide) sigCert4 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 57) sigPrime7075877 (by decide) (by decide) sigCert5 h he
  · exact sigmaCertificate_sound (L := 21227629) (u := 21) sigPrime21227629 (by decide) (by decide) sigCert6 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 63) sigPrime7075877 (by decide) (by decide) sigCert7 h he
  · exact sigmaCertificate_sound (L := 31841443) (u := 15) sigPrime31841443 (by decide) (by decide) sigCert8 h he
  · exact sigmaCertificate_sound (L := 31841443) (u := 16) sigPrime31841443 (by decide) (by decide) sigCert9 h he
  · exact sigmaCertificate_sound (L := 73453) (u := 6938) sigPrime73453 (by decide) (by decide) sigCert10 h he
  · exact sigmaCertificate_sound (L := 832457) (u := 614) sigPrime832457 (by decide) (by decide) sigCert11 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 74) sigPrime7075877 (by decide) (by decide) sigCert12 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 76) sigPrime7075877 (by decide) (by decide) sigCert13 h he
  · exact sigmaCertificate_sound (L := 21227629) (u := 26) sigPrime21227629 (by decide) (by decide) sigCert14 h he
  · exact sigmaCertificate_sound (L := 21227629) (u := 28) sigPrime21227629 (by decide) (by decide) sigCert15 h he
  · exact sigmaCertificate_sound (L := 31841443) (u := 20) sigPrime31841443 (by decide) (by decide) sigCert16 h he
  · exact sigmaCertificate_sound (L := 31841443) (u := 24) sigPrime31841443 (by decide) (by decide) sigCert17 h he
  · exact sigmaCertificate_sound (L := 21227629) (u := 36) sigPrime21227629 (by decide) (by decide) sigCert18 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 108) sigPrime7075877 (by decide) (by decide) sigCert19 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 114) sigPrime7075877 (by decide) (by decide) sigCert20 h he
  · exact sigmaCertificate_sound (L := 21227629) (u := 42) sigPrime21227629 (by decide) (by decide) sigCert21 h he
  · exact sigmaCertificate_sound (L := 7075877) (u := 126) sigPrime7075877 (by decide) (by decide) sigCert22 h he
  · exact sigmaCertificate_sound (L := 31841443) (u := 30) sigPrime31841443 (by decide) (by decide) sigCert23 h he

private theorem cert31841443 : Nat.Prime 31841443 := by
  apply lucas_primality _ (2 : ZMod 31841443)
  · change (2 : ZMod 31841443) ^ 31841442 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ 2 * 3 * 3 * 17 * 17 * 6121 at hd
    simp only [or_assoc, hq.dvd_mul, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 2) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 3) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 17) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 6121) hq.two_le] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem cert127365773 : Nat.Prime 127365773 := by
  apply lucas_primality _ (2 : ZMod 127365773)
  · change (2 : ZMod 127365773) ^ 127365772 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ 2 * 2 * 31841443 at hd
    simp only [or_assoc, hq.dvd_mul, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 2) hq.two_le, Nat.dvd_prime_two_le cert31841443 hq.two_le] at hd
    rcases hd with rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem cert254731571 : Nat.Prime 254731571 := by
  apply lucas_primality _ (2 : ZMod 254731571)
  · change (2 : ZMod 254731571) ^ 254731570 = 1
    reduce_mod_char
  · intro q hq hd
    change q ∣ 2 * 5 * 17 * 43 * 34847 at hd
    simp only [or_assoc, hq.dvd_mul, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 2) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 5) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 17) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 43) hq.two_le, Nat.dvd_prime_two_le (by norm_num : Nat.Prime 34847) hq.two_le] at hd
    rcases hd with rfl | rfl | rfl | rfl | rfl
    all_goals
      simp only [Nat.reduceSub, Nat.reduceDiv]
      reduce_mod_char
      decide

private theorem factor_of_totient {q n : ℕ} (hq : q.Prime) (hd : q ∣ n.totient) :
    q - 1 ∣ n.totient ∨
      ∃ p : ℕ, p.Prime ∧ q ∣ p - 1 ∧ p - 1 ∣ n.totient := by
  have h : q ∣ n * ∏ p ∈ n.primeFactors, (p - 1) := by
    rw [← Nat.totient_mul_prod_primeFactors]
    exact dvd_mul_of_dvd_left hd _
  rcases hq.dvd_mul.mp h with hqn | hprod
  · left
    simpa [Nat.totient_prime hq] using Nat.totient_dvd_of_dvd hqn
  · obtain ⟨p, hp, hqp⟩ := (hq.prime.dvd_finsetProd_iff _).mp hprod
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Or.inr ⟨p, hprime, hqp, by
      simpa [Nat.totient_prime hprime] using
        Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hp)⟩

private theorem nonTot509463092 (n : ℕ) : n.totient ≠ 509463092 := by
  intro he
  have hd : 127365773 ∣ n.totient := by rw [he]; decide
  rcases factor_of_totient cert127365773 hd with h | ⟨p, hp, ⟨k, hk⟩, h⟩
  · rw [he] at h
    norm_num at h
  · rw [he] at h
    have hb := Nat.le_of_dvd (by decide : 0 < 509463092) h
    have hp2 := hp.two_le
    have hkle : k ≤ 4 := by omega
    have hcases : p = 127365774 ∨ p = 254731547 ∨ p = 382097320 ∨ p = 509463093 := by
      interval_cases k <;> omega
    rcases hcases with rfl | rfl | rfl | rfl <;> norm_num at hp

private theorem nonTot509463142 (n : ℕ) : n.totient ≠ 509463142 := by
  intro he
  have hd : 254731571 ∣ n.totient := by rw [he]; decide
  rcases factor_of_totient cert254731571 hd with h | ⟨p, hp, ⟨k, hk⟩, h⟩
  · rw [he] at h
    norm_num at h
  · rw [he] at h
    have hb := Nat.le_of_dvd (by decide : 0 < 509463142) h
    have hp2 := hp.two_le
    have hkle : k ≤ 2 := by omega
    have hcases : p = 254731572 ∨ p = 509463143 := by
      interval_cases k <;> omega
    rcases hcases with rfl | rfl <;> norm_num at hp

private theorem no_second_preimage
    (preds : ∀ x : ℕ, Even x → f x = 254731536 → x = 509463092 ∨ x = 509463142)
    (left : ∀ u : ℕ, u.totient ≠ 509463092)
    (right : ∀ u : ℕ, u.totient ≠ 509463142) (z : ℕ) : f (f z) ≠ 254731536 := by
  intro h
  have small (x : ℕ) (hx : x ≤ 2) : f x ≠ 254731536 := by
    interval_cases x <;> decide
  have hx : 2 < f z := by
    by_contra! hs
    exact small _ hs h
  have hs : 2 < ArithmeticFunction.sigma 1 z :=
    lt_of_lt_of_le hx (Nat.totient_le _)
  exact (preds _ (Nat.totient_even hs) h).elim (left _) (right _)

private theorem cycle_has_second_preimage {m : ℕ} (hm : IsCycleMin m) : ∃ z : ℕ, f (f z) = m := by
  obtain ⟨_ | k, hk, hreturn, _⟩ := hm
  · omega
  refine ⟨f^[k + k] m, ?_⟩
  calc
    f (f (f^[k + k] m)) = f^[(k + k + 1) + 1] m := by simp only [Function.iterate_succ_apply']
    _ = f^[k + 1] (f^[k + 1] m) := by
      rw [← Function.iterate_add_apply, show (k + k + 1) + 1 = (k + 1) + (k + 1) by omega]
    _ = m := by rw [hreturn, hreturn]

end OMA.S_oeis_a376256

open OMA.S_oeis_a376256 in
theorem OMA.solution : type_of% @OMA.S_oeis_a376256.main := by
  intro hm
  obtain ⟨z, hz⟩ := cycle_has_second_preimage hm
  exact no_second_preimage (fun _ he h => sigma_predecessor (totient_targets h) he)
    nonTot509463092 nonTot509463142 z hz
