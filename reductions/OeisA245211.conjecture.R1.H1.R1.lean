import OMAReductions.R_OeisA245211_conjecture_R1

-- Credit: @FiorenzoParascandolo1

/-! A cofactor admits at most one coprime prime-power completion to a fixed
point. For a powerful cofactor, a repeated prime is the largest prime whose
square divides the reduced numerator. Only two exponents need testing.
The moment and prime-power tail calculations adapt the parent
reductions by desenyon and DomTheDeveloper. The rounding argument extends the
two-prime calculation in umaia1234/agentic-conjectures to arbitrary cofactors. -/

open Finset OeisA245211

namespace OMA.R_OeisA245211_conjecture_R1_H1_R1

private theorem split_prime {n : ℕ}
    (h : ¬ ∀ p : ℕ, p.Prime → p ∣ n → p ^ 2 ∣ n) :
    ∃ m p : ℕ, n = m * p ∧ p.Prime ∧ m.Coprime p := by
  by_contra hnone
  apply h
  intro p hp hpn
  obtain ⟨m, hm⟩ := hpn
  have heq : n = m * p := hm.trans (Nat.mul_comm p m)
  by_contra hsq
  have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr fun hd => hsq (by
    rw [hm, sq]
    exact Nat.mul_dvd_mul_left p hd)).symm
  exact hnone ⟨m, p, heq, hp, hcop⟩

private theorem split_powerful {n : ℕ} (hn : 1 < n)
    (h : ∀ t : ℕ, t.Prime → t ∣ n → t ^ 2 ∣ n) :
    ∃ m p e : ℕ, 0 < m ∧ (∀ t : ℕ, t.Prime → t ∣ m → t ^ 2 ∣ m) ∧
      p.Prime ∧ 2 ≤ e ∧ n = m * p ^ e ∧ m.Coprime p := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn.ne'
  have hn0 : n ≠ 0 := (lt_trans Nat.zero_lt_one hn).ne'
  refine ⟨ordCompl[p] n, p, n.factorization p, Nat.ordCompl_pos p hn0, ?_, hp,
    (hp.pow_dvd_iff_le_factorization hn0).mp (h p hp hd), ?_, (Nat.coprime_ordCompl hp hn0).symm⟩
  · intro t ht htm
    apply Nat.dvd_ordCompl_of_dvd_not_dvd (h t ht (htm.trans (Nat.ordCompl_dvd n p)))
    exact fun hdvd => Nat.not_dvd_ordCompl hp hn0 ((hp.dvd_of_dvd_pow hdvd).trans htm)
  · exact (Nat.ordProj_mul_ordCompl_eq_self n p).symm.trans (Nat.mul_comm _ _)

private theorem core_moment_eq {x : ℕ} (hx : x ≠ 0) :
    (∑ d ∈ x.divisors, d * d.divisors.card) = a x + x * x.divisors.card := by
  conv_lhs => rw [← Nat.insert_self_properDivisors hx, sum_insert Nat.self_notMem_properDivisors]
  simp [a, add_comm]

private theorem core_moment_mul {x y : ℕ} (h : x.Coprime y) :
    (∑ d ∈ (x*y).divisors, d * d.divisors.card) = (∑ d ∈ x.divisors, d * d.divisors.card) * (∑ d ∈ y.divisors, d * d.divisors.card) := by
  rw [h.divisors_mul, sum_map]
  change (∑ z ∈ (x.divisors ×ˢ y.divisors).attach,
    z.val.1 * z.val.2 * (z.val.1 * z.val.2).divisors.card) = _
  rw [sum_attach (f := fun z : ℕ × ℕ => z.1*z.2*(z.1*z.2).divisors.card),
    sum_product, sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [((h.coprime_dvd_left (Nat.dvd_of_mem_divisors hi)).coprime_dvd_right
    (Nat.dvd_of_mem_divisors hj)).card_divisors_mul]
  ring

private theorem core_a_pos {x : ℕ} (hx : 1 < x) : 0 < a x := by
  have h := Finset.single_le_sum (f := fun d : ℕ => d*d.divisors.card)
    (fun _ _ => Nat.zero_le _) (Nat.one_mem_properDivisors_iff_one_lt.mpr hx)
  change 1 ≤ _
  simpa [a] using h

private theorem core_card_pos {x : ℕ} (hx : 0 < x) : 0 < x.divisors.card :=
  Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr hx.ne'⟩

private theorem core_card_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (p^e).divisors.card = e+1 := by simp [Nat.divisors_prime_pow hp]

private theorem core_pow_step {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p^(k+1)) = a (p^k) + p^k*(k+1) := by
  simp only [a, Nat.properDivisors_prime_pow hp, sum_map, Function.Embedding.coeFn_mk, core_card_pow hp, sum_range_succ]

private theorem core_pow_one_mod {p : ℕ} (hp : p.Prime) (k : ℕ) :
    a (p^(k+1)) % p = 1 := by
  induction k with
  | zero => simp [a, hp.properDivisors, Nat.mod_eq_of_lt hp.one_lt]
  | succ k ih =>
    rw [core_pow_step hp, Nat.add_mod]
    have hd : p ∣ p^(k+1)*(k+1+1) := (dvd_pow_self p (by omega : k+1 ≠ 0)).trans (dvd_mul_right _ _)
    simp only [Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, ih, Nat.mod_eq_of_lt hp.one_lt]

private theorem core_power_cut {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (he : 0 < e) (hc : m.Coprime p) (hf : a (m*p^e) = m*p^e) :
    let F := a m + m*m.divisors.card
    let D := m - (e+1)*a m
    0 < D ∧ p^e ∣ F ∧ F*a (p^e) = D*p^e := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let P := p^(k+1)
  let F := a m + m*m.divisors.card
  let D := m-(k+1+1)*a m
  change 0 < D ∧ P ∣ F ∧ F*a P = D*P
  have hP : 0 < P := pow_pos hp.pos _
  have hF : 0 < F := Nat.add_pos_right _ (Nat.mul_pos hm (core_card_pos hm))
  have hA : 0 < a P := core_a_pos (Nat.one_lt_pow (by omega : k+1 ≠ 0) hp.one_lt)
  have hcP : m.Coprime P := hc.pow_right _
  have h := core_moment_mul hcP
  rw [core_moment_eq (Nat.mul_pos hm hP).ne', hf, hcP.card_divisors_mul,
    core_moment_eq hm.ne', core_moment_eq hP.ne', core_card_pow hp] at h
  have hbal : F*a P + ((k+1+1)*a m)*P = m*P := by
    change m*P+m*P*(m.divisors.card*(k+1+1)) =
      (a m+m*m.divisors.card)*(a P+P*(k+1+1)) at h
    dsimp only [F]
    nlinarith only [h]
  have hlt : (k+1+1)*a m < m := by
    by_contra! hn
    have := Nat.mul_le_mul_right P hn
    have := Nat.mul_pos hF hA
    omega
  have hD : 0 < D := Nat.sub_pos_of_lt hlt
  have heq : F*a P = D*P := by
    have hsum : D+(k+1+1)*a m=m := Nat.sub_add_cancel hlt.le
    nlinarith only [hbal, congrArg (·*P) hsum]
  have hdiv : P ∣ a P*F := ⟨D, by rw [mul_comm (a P), heq, mul_comm]⟩
  have hcop : p.Coprime (a P) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro hd
    have hh : a P % p = 1 := core_pow_one_mod hp k
    rw [Nat.mod_eq_zero_of_dvd hd] at hh
    omega
  exact ⟨hD, (hcop.pow_left _).dvd_of_dvd_mul_left hdiv, heq⟩

private theorem round_tail_upper {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p*a (p^(k+1)) < (k+1)*p^(k+1)+a (p^(k+1)) := by
  induction k with
  | zero => simp [a, hp.properDivisors]
  | succ k ih =>
    rw [core_pow_step hp (k+1), pow_succ p (k+1)]
    nlinarith only [ih, pow_pos hp.pos (k+1)]

private theorem prime_from_cofactor {p e D F : ℕ} (hp : p.Prime) (he : 0 < e) (hF : 0 < F)
    (hbal : D*p^e = F*a (p^e)) : (e*F-1)/D+1 = p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  let Q := p^(k+1)
  let B := a (p^(k+1))
  change D*Q = F*B at hbal
  have hQ : 0 < Q := pow_pos hp.pos _
  have hlow : (k+1)*Q ≤ p*B := by
    dsimp only [Q, B]
    rw [core_pow_step hp k, pow_succ]
    nlinarith only [Nat.zero_le (p*a (p^k))]
  have hupp : p*B < (k+1)*Q+B := round_tail_upper hp k
  have h1 : (k+1)*F ≤ p*D := by
    refine Nat.le_of_mul_le_mul_left ?_ hQ
    calc
      Q*((k+1)*F) = F*((k+1)*Q) := by ring
      _ ≤ F*(p*B) := Nat.mul_le_mul_left _ hlow
      _ = Q*(p*D) := by nlinarith only [congrArg (p*·) hbal]
  have h2 : p*D < (k+1)*F+D := by
    apply (Nat.mul_lt_mul_left hQ).mp
    calc
      Q*(p*D) = F*(p*B) := by nlinarith only [congrArg (p*·) hbal]
      _ < F*((k+1)*Q+B) := (Nat.mul_lt_mul_left hF).mpr hupp
      _ = Q*((k+1)*F+D) := by nlinarith only [hbal]
  have hp1 : p-1+1=p := Nat.sub_add_cancel (by have := hp.pos; omega)
  have hleft : (p-1)*D < (k+1)*F := by
    nlinarith only [h2, congrArg (·*D) hp1]
  have hfloor : ((k+1)*F-1)/D = p-1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · rw [hp1]
      omega
  rw [hfloor, hp1]

private theorem reduced_numerator {m P F D A T c : Nat}
    (hm : 0 < m) (hP : 0 < P) (hT : 0 < T) (hcop : P.Coprime A)
    (hdvd : P ∣ F) (hcut : F*A = D*P) (hlin : m*T = D+c*F) :
    let B := F / F.gcd m
    P = B / B.gcd T := by
  let g := F.gcd m
  let B := F/g
  let M := m/g
  change P = B / B.gcd T
  have hg : 0 < g := Nat.gcd_pos_of_pos_right F hm
  have hgb : g*B = F := Nat.mul_div_cancel' (Nat.gcd_dvd_left F m)
  have hgm : g*M = m := Nat.mul_div_cancel' (Nat.gcd_dvd_right F m)
  have hbm : B.Coprime M := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨k, hk⟩ := hdvd
  have hda : D=A*k := by
    apply Nat.eq_of_mul_eq_mul_right hP
    calc
      D*P = F*A := hcut.symm
      _ = (A*k)*P := by rw [hk]; ac_rfl
  have heval : F.gcd (m*T)=k := by
    rw [hlin, Nat.gcd_add_mul_right_right, hk, hda, Nat.gcd_mul_right,
      hcop.gcd_eq_one, Nat.one_mul]
  have hnorm : F.gcd (m*T)=g*(B.gcd T) := by
    calc
      F.gcd (m*T) = (g*B).gcd (g*(M*T)) := by rw [← Nat.mul_assoc, hgm, hgb]
      _ = g*(B.gcd T) := by rw [Nat.gcd_mul_left, hbm.symm.gcd_mul_left_cancel_right]
  apply Nat.eq_div_of_mul_eq_left (Nat.ne_of_gt (Nat.gcd_pos_of_pos_right B hT))
  apply Nat.eq_of_mul_eq_mul_left hg
  calc
    g*(P*(B.gcd T)) = P*(g*(B.gcd T)) := by ac_rfl
    _ = P*k := by rw [← hnorm, heval]
    _ = g*B := hk.symm.trans hgb.symm

private theorem core_prime_numerator {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (he : 0 < e) (hc : m.Coprime p) (hf : a (m*p^e) = m*p^e) :
    let F := a m + m*m.divisors.card
    let B := F / F.gcd m
    let T := 1+(e+1)*m.divisors.card
    p^e = B / B.gcd T ∧ ∃ L : ℕ, B = p^e*L ∧ L ∣ T := by
  let F := a m + m*m.divisors.card
  let B := F / F.gcd m
  let T := 1+(e+1)*m.divisors.card
  let D := m-(e+1)*a m
  change p^e=B/B.gcd T ∧ ∃ L : ℕ, B=p^e*L ∧ L ∣ T
  obtain ⟨hD, hdvd, hcut⟩ := core_power_cut hm hp he hc hf
  change 0 < D at hD
  change p^e ∣ F at hdvd
  change F*a (p^e)=D*p^e at hcut
  have hcop : p.Coprime (a (p^e)) := by
    apply hp.coprime_iff_not_dvd.mpr
    intro h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
    have hmod := core_pow_one_mod hp k
    rw [Nat.mod_eq_zero_of_dvd h] at hmod
    contradiction
  have hsum : D+(e+1)*a m=m := Nat.sub_add_cancel (Nat.lt_of_sub_pos hD).le
  have hlin : m*T=D+(e+1)*F := by
    dsimp only [T, F]
    nlinarith only [hsum]
  have hT : 0 < T := by dsimp only [T]; omega
  have heq : p^e=B/B.gcd T := reduced_numerator hm (pow_pos hp.pos _) hT
    (hcop.pow_left _) hdvd hcut hlin
  refine ⟨heq, B.gcd T, ?_, Nat.gcd_dvd_right B T⟩
  rw [heq, Nat.div_mul_cancel (Nat.gcd_dvd_left B T)]

private theorem core_cofactor_budget {p m : ℕ} (hp : 1 < p) (hm : 1 < m)
    (hfix : a (p*m) = p*m) : m.divisors.card < p := by
  let f := fun d : ℕ => d * d.divisors.card
  have hlt : m < p*m := by nlinarith
  have hm' : m ∈ (p*m).properDivisors :=
    Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _, hlt⟩
  have h1 : 1 ∈ (p*m).properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
  have h1' : 1 ∈ (p*m).properDivisors.erase m :=
    mem_erase.mpr ⟨by omega, h1⟩
  have hs := single_le_sum (f := f) (fun _ _ => Nat.zero_le _) h1'
  have ht := sum_erase_add (p*m).properDivisors f hm'
  change (∑ d ∈ (p*m).properDivisors, f d) = p*m at hfix
  rw [hfix] at ht
  have hf : f 1 = 1 := by simp [f]
  rw [hf] at hs
  change _ + m * m.divisors.card = p*m at ht
  have hstrict : m * m.divisors.card < p*m := by omega
  rw [Nat.mul_comm p m] at hstrict
  exact (Nat.mul_lt_mul_left (by omega : 0 < m)).mp hstrict

private theorem core_prime_budget {m p e : ℕ} (hm : 1 < m) (hp : p.Prime)
    (he : 0 < e) (hc : m.Coprime p) (hf : a (m*p^e) = m*p^e) :
    e*m.divisors.card < p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero he.ne'
  have hP : 0 < p^k := pow_pos hp.pos _
  have hgt : 1 < m*p^k := hm.trans_le (Nat.le_mul_of_pos_right m hP)
  have hsplit : p*(m*p^k) = m*p^(k+1) := by rw [pow_succ]; ac_rfl
  have h := core_cofactor_budget hp.one_lt hgt (by simpa only [hsplit] using hf)
  rw [(hc.pow_right k).card_divisors_mul] at h
  have hcard : (p^k).divisors.card = k+1 := by simp [Nat.divisors_prime_pow hp]
  rwa [hcard,Nat.mul_comm] at h

private theorem core_residual_budget {m p e : ℕ} (hm : 1 < m) (hp : p.Prime)
    (he : 0 < e) (hc : m.Coprime p) (hf : a (m*p^e) = m*p^e) :
    1+(e+1)*m.divisors.card < 2*p := by
  have hb := core_prime_budget hm hp he hc hf
  have hh : m.divisors.card ≤ e*m.divisors.card :=
    Nat.le_mul_of_pos_left _ he
  rw [Nat.add_mul, Nat.one_mul]
  omega

private theorem prime_candidate_strict_mono {e f F De Df : Nat}
    (hef : e < f) (hDf : 0 < Df) (hDF : Df ≤ De) (hF : De ≤ F) (he : 0 < e) :
    (e * F - 1) / De + 1 < (f * F - 1) / Df + 1 := by
  have hDe := Nat.lt_of_lt_of_le hDf hDF
  have hprod := Nat.mul_pos he (Nat.lt_of_lt_of_le hDe hF)
  have hstep := Nat.mul_le_mul_right F (Nat.succ_le_of_lt hef)
  rw [Nat.succ_mul] at hstep
  have hshift : e * F - 1 + De ≤ f * F - 1 := by omega
  have hdiv := Nat.div_le_div hshift hDF (Nat.ne_of_gt hDf)
  rw [Nat.add_div_right _ hDe] at hdiv
  omega

private theorem cofactor_candidate_strict_mono {e f F m A : Nat}
    (he : 0 < e) (hef : e < f) (hF : m ≤ F) (hgap : (f + 1) * A < m) :
    (e * F - 1) / (m - (e + 1) * A) + 1 <
      (f * F - 1) / (m - (f + 1) * A) + 1 := by
  have hsteps := Nat.mul_le_mul_right A (Nat.succ_le_succ (Nat.le_of_lt hef))
  apply prime_candidate_strict_mono hef (Nat.sub_pos_of_lt hgap) _ _ he
  · exact Nat.sub_le_sub_left hsteps m
  · exact Nat.le_trans (Nat.sub_le _ _) hF

private theorem core_distinct_power_extensions {p q e f L M : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (he : 0 < e) (hef : e < f)
    (hLpos : 0 < L) (hL : L < 2*p) (hbal : p^e*L = q^f*M) : False := by
  have hd : q^f ∣ p^e*L := ⟨M, hbal⟩
  have hc := Nat.coprime_pow_primes f e hq hp hpq.ne'
  have hle : q^f ≤ L := Nat.le_of_dvd hLpos (hc.dvd_of_dvd_mul_left hd)
  have hpow : q^2 ≤ q^f := Nat.pow_le_pow_right hq.pos (by omega)
  have hlin : 2*q ≤ q^2 := by
    simpa only [pow_two] using Nat.mul_le_mul_right q hq.two_le
  omega

private theorem core_largest_square {p e L B : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hLpos : 0 < L) (hL : L < 2*p) (hbal : B = p^e*L) :
    p = (B.primeFactors.filter (fun r => r^2 ∣ B)).sup id ∧
      (e = B.factorization p ∨ e = B.factorization p - 1) := by
  have hBpos : B ≠ 0 := hbal ▸ (Nat.mul_pos (pow_pos hp.pos _) hLpos).ne'
  have hpow : p^e ∣ B := ⟨L,hbal⟩
  have hpsq : p^2 ∣ B := (pow_dvd_pow p he).trans hpow
  constructor
  · apply le_antisymm
    · apply Finset.le_sup (f := id)
      exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
        ⟨hp,(dvd_pow_self p (by omega : e ≠ 0)).trans hpow,hBpos⟩,hpsq⟩
    · apply Finset.sup_le
      intro q hqmem
      obtain ⟨hqprime,hqsq⟩ := Finset.mem_filter.mp hqmem
      have hq := Nat.prime_of_mem_primeFactors hqprime
      change q ≤ p
      by_contra! hlt
      have hcop := Nat.coprime_pow_primes 2 e hq hp hlt.ne'
      rw [hbal] at hqsq
      have hle := Nat.le_of_dvd hLpos (hcop.dvd_of_dvd_mul_left hqsq)
      have hsq : 2*q ≤ q^2 := by simpa only [pow_two] using Nat.mul_le_mul_right q hq.two_le
      omega
  · have hle : L.factorization p ≤ 1 := by
      by_contra! hh
      have hd := (hp.pow_dvd_iff_le_factorization hLpos.ne').mpr (by omega : 2 ≤ L.factorization p)
      have hle := Nat.le_of_dvd hLpos hd
      have hsq : 2*p ≤ p^2 := by simpa only [pow_two] using Nat.mul_le_mul_right p hp.two_le
      omega
    have hval : B.factorization p = e+L.factorization p := by
      rw [hbal, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hLpos.ne',
        Finsupp.add_apply, Nat.factorization_pow_self hp]
    omega

private theorem nontrivial_cofactor {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (he : 0 < e) (hc : m.Coprime p) (hf : a (m*p^e) = m*p^e) : 1 < m := by
  by_contra! h
  have hm1 : m = 1 := by omega
  subst m
  have hd : p^e ∣ 1 := by simpa [a] using (core_power_cut hm hp he hc hf).2.1
  exact (Nat.not_lt_of_ge (Nat.le_of_dvd Nat.one_pos hd)) (Nat.one_lt_pow he.ne' hp.one_lt)

private theorem completion_data {m p e : ℕ} (hm : 0 < m) (hp : p.Prime)
    (he : 0 < e) (hc : m.Coprime p) (hf : a (m*p^e) = m*p^e) :
    let F := a m + m*m.divisors.card
    let D := m-(e+1)*a m
    let B := F / F.gcd m
    let T := 1+(e+1)*m.divisors.card
    0 < D ∧ (e*F-1)/D+1 = p ∧ p^e = B/B.gcd T ∧ T < 2*p ∧
      ∃ L : ℕ, 0 < L ∧ L < 2*p ∧ B = p^e*L := by
  let F := a m + m*m.divisors.card
  let D := m-(e+1)*a m
  let B := F / F.gcd m
  let T := 1+(e+1)*m.divisors.card
  have hF : 0 < F := Nat.add_pos_right _ (Nat.mul_pos hm (core_card_pos hm))
  obtain ⟨hD, _, hbal⟩ := core_power_cut hm hp he hc hf
  have hround : (e*F-1)/D+1 = p := prime_from_cofactor hp he hF hbal.symm
  obtain ⟨hnum, L, hL, hdL⟩ := core_prime_numerator hm hp he hc hf
  have hT : T < 2*p := core_residual_budget (nontrivial_cofactor hm hp he hc hf) hp he hc hf
  have hTpos : 0 < T := by dsimp [T]; omega
  exact ⟨hD, hround, hnum, hT, L, Nat.pos_of_dvd_of_pos hdL hTpos,
    (Nat.le_of_dvd hTpos hdL).trans_lt hT, hL⟩

/-- A positive cofactor has at most one coprime prime-power completion to a fixed point. -/
theorem unique_completion {m p q e f : ℕ} (hm : 0 < m) (hp : p.Prime) (hq : q.Prime)
    (he : 0 < e) (hf : 0 < f) (hcp : m.Coprime p) (hcq : m.Coprime q)
    (hpe : a (m*p^e) = m*p^e) (hqf : a (m*q^f) = m*q^f) : p = q ∧ e = f := by
  let F := a m + m*m.divisors.card
  have hmF : m ≤ F := (Nat.le_mul_of_pos_right m (core_card_pos hm)).trans (Nat.le_add_left _ _)
  have ordered (p q e f : ℕ) (hp : p.Prime) (hq : q.Prime) (he : 0 < e) (hf : 0 < f)
      (hc : m.Coprime p) (hd : m.Coprime q) (h : a (m*p^e) = m*p^e)
      (h' : a (m*q^f) = m*q^f) (hef : e < f) : False := by
    obtain ⟨_, hr, _, _, L, hL, hLs, hLe⟩ := completion_data hm hp he hc h
    obtain ⟨hD, hs, _, _, M, _, _, hMe⟩ := completion_data hm hq hf hd h'
    have hpq := cofactor_candidate_strict_mono he hef hmF (Nat.lt_of_sub_pos hD)
    rw [hr, hs] at hpq
    exact core_distinct_power_extensions hp hq hpq he hef hL hLs (hLe.symm.trans hMe)
  rcases lt_trichotomy e f with hef | rfl | hfe
  · exact (ordered p q e f hp hq he hf hcp hcq hpe hqf hef).elim
  · have hp' := (completion_data hm hp he hcp hpe).2.1
    have hq' := (completion_data hm hq hf hcq hqf).2.1
    exact ⟨hp'.symm.trans hq', rfl⟩
  · exact (ordered q p f e hq hp hf he hcq hcp hqf hpe hfe).elim

/-- Exclude the one possible simple prime for a powerful cofactor. -/
def H1 : Prop := ∀ m : ℕ, 1 < m → (∀ t : ℕ, t.Prime → t ∣ m → t^2 ∣ m) →
  2*a m < m →
  let D := m - 2*a m
  let F := a m + m*m.divisors.card
  D ∣ F → (F/D).Prime → ¬ m.Coprime (F/D)

/-- For a repeated prime, the reduced numerator determines its base and
leaves only its multiplicity or one less as possible exponents. -/
def H2 : Prop := ∀ m : ℕ, 1 < m → (∀ t : ℕ, t.Prime → t ∣ m → t^2 ∣ m) →
  let F := a m + m*m.divisors.card
  let B := F/F.gcd m
  let p := (B.primeFactors.filter (fun r => r^2 ∣ B)).sup id
  let v := B.factorization p
  ∀ e ∈ ({v-1, v} : Finset ℕ), 2 ≤ e → (e+1)*a m < m →
    let D := m-(e+1)*a m
    let T := 1+(e+1)*m.divisors.card
    p.Prime → m.Coprime p → (e*F-1)/D+1 = p → T < 2*p →
      p^e = B/B.gcd T → (F/p^e)*a (p^e) ≠ D

theorem main : H1 → H2 → OMA.R_OeisA245211_conjecture_R1.H1 := by
  intro hsimple hrepeated n hn hfix
  by_cases hpower : ∀ t : ℕ, t.Prime → t ∣ n → t^2 ∣ n
  · have hn1 : 1 < n := by
      by_contra! h
      have heq : n = 1 := by omega
      simp [heq, a] at hfix
    obtain ⟨m, p, e, hm, hmpow, hp, he, rfl, hc⟩ := split_powerful hn1 hpower
    let F := a m + m*m.divisors.card
    let D := m-(e+1)*a m
    obtain ⟨hD, hdvd, hbal⟩ := core_power_cut hm hp (by omega : 0 < e) hc hfix
    change 0 < D at hD
    change p^e ∣ F at hdvd
    change F*a (p^e) = D*p^e at hbal
    have hsmall : (e+1)*a m < m := Nat.lt_of_sub_pos hD
    let B := F/F.gcd m
    let T := 1+(e+1)*m.divisors.card
    let r := (B.primeFactors.filter (fun t => t^2 ∣ B)).sup id
    obtain ⟨_, hround, hnum, hT, L, hLpos, hL, hLe⟩ :=
      completion_data hm hp (by omega : 0 < e) hc hfix
    obtain ⟨hbase, hexp⟩ := core_largest_square hp he hLpos hL hLe
    change p = r at hbase
    have hmem : e ∈ ({B.factorization p-1, B.factorization p} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]
      exact hexp.symm
    have hm1 := nontrivial_cofactor hm hp (by omega : 0 < e) hc hfix
    have hbad := hrepeated m hm1 hmpow
    change ∀ i ∈ ({B.factorization r-1, B.factorization r} : Finset ℕ), 2 ≤ i →
      (i+1)*a m < m → r.Prime → m.Coprime r → (i*F-1)/(m-(i+1)*a m)+1 = r →
      1+(i+1)*m.divisors.card < 2*r → r^i = B/B.gcd (1+(i+1)*m.divisors.card) →
      (F/r^i)*a (r^i) ≠ m-(i+1)*a m at hbad
    rw [← hbase] at hbad
    apply False.elim (hbad e hmem he hsmall hp hc hround hT hnum ?_)
    apply Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos e)
    calc
      (F/p^e*a (p^e))*p^e = (F/p^e*p^e)*a (p^e) := by ring
      _ = D*p^e := by rw [Nat.div_mul_cancel hdvd, hbal]
  · obtain ⟨m, q, rfl, hq, hc⟩ := split_prime hpower
    by_cases hmpow : ∀ t : ℕ, t.Prime → t ∣ m → t^2 ∣ m
    · have hm : 0 < m := by by_contra! h; simp [show m=0 by omega] at hn
      have hqfix : a (m*q^1) = m*q^1 := by simpa only [pow_one] using hfix
      obtain ⟨hD, _, hbal⟩ := core_power_cut hm hq (by decide : 0 < 1) hc hqfix
      let F := a m + m*m.divisors.card
      let D := m-2*a m
      change 0 < D at hD
      have haq : a q = 1 := by simp [a, hq.properDivisors]
      have hrel : F = D*q := by simpa [F, D, haq] using hbal
      have hquot := Nat.eq_div_of_mul_eq_right hD.ne' hrel.symm
      have hm1 := nontrivial_cofactor hm hq (by decide : 0 < 1) hc hqfix
      have hbad := hsimple m hm1 hmpow (Nat.lt_of_sub_pos hD)
      change D ∣ F → (F/D).Prime → ¬ m.Coprime (F/D) at hbad
      rw [← hquot] at hbad
      exact False.elim (hbad ⟨q, hrel⟩ hq hc)
    · obtain ⟨k, p, rfl, hp, hcop⟩ := split_prime hmpow
      exact ⟨k, p, q, rfl, hp, hq, hcop, hc⟩

end OMA.R_OeisA245211_conjecture_R1_H1_R1
